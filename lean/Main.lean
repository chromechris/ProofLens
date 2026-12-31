/-
ProofLens extractor.

Elaborates a Lean file and writes a JSON "trace" of what Lean actually did:
every tactic the user wrote, with the goals before and after it, the lemmas
that ended up in the proof term, and the declarations and messages of the file.

Everything downstream (the explanations, the viewer) is built from this trace,
never from a guess about what the source text means.

Usage (from this directory):  lake exe prooflens-extract <input.lean> <output.json> [<setup.json>]
-/
import Lean

open Lean Elab Meta

namespace ProofLens

/-- True for syntax the user typed, false for syntax produced by macro expansion. -/
def isOriginal (stx : Syntax) : Bool :=
  match stx.getHeadInfo with
  | .original .. => true
  | _ => false

/-- Source range of a piece of syntax: 1-based lines, 0-based codepoint columns. -/
def posJson (fm : FileMap) (stx : Syntax) : Option Json := do
  let s ← stx.getPos?
  let e ← stx.getTailPos?
  let sp := fm.toPosition s
  let ep := fm.toPosition e
  some <| Json.mkObj [
    ("line", toJson sp.line), ("col", toJson sp.column),
    ("endLine", toJson ep.line), ("endCol", toJson ep.column)]

/-- Operations in `e` that are written like ordinary arithmetic and are not: division of
natural numbers (it rounds down) and their subtraction (it stops at 0), division of
integers, the natural-number square root and predecessor. Printed, `n / 3` looks the
same whether `n` is a natural number or a real one; only the term tells them apart. -/
def traps (e : Expr) : Array String := Id.run do
  let has (p : Expr → Bool) : Bool := (e.find? p).isSome
  let op (fn ty : Name) (x : Expr) : Bool := x.isAppOfArity fn 6 && (x.getArg! 0).isConstOf ty
  let mut found := #[]
  if has (op ``HDiv.hDiv ``Nat) then found := found.push "natDiv"
  if has (op ``HSub.hSub ``Nat) then found := found.push "natSub"
  if has (op ``HDiv.hDiv ``Int) then found := found.push "intDiv"
  -- A `/` that divides exactly (rationals, reals) beside one that rounds: the note on the
  -- rounding one then has to say that not every `/` of the formula is of that kind.
  if has (fun x => x.isAppOfArity ``HDiv.hDiv 6
      && !(x.getArg! 0).isConstOf ``Nat && !(x.getArg! 0).isConstOf ``Int) then
    found := found.push "otherDiv"
  if has (·.isConstOf ``Nat.sqrt) then found := found.push "natSqrt"
  if has (·.isConstOf ``Nat.pred) then found := found.push "natPred"
  return found

/-- Whether nothing in `e` shows what kind of number it is: numerals, whole numbers carried
over by a cast, and arithmetic on these. -/
partial def onlyWhole (e : Expr) : Bool :=
  match e.consumeMData.getAppFn, e.consumeMData.getAppArgs with
  | .const n _, a =>
    if n == ``OfNat.ofNat || n == ``Nat.cast || n == ``Int.cast || n == ``Zero.zero || n == ``One.one then true
    else if #[``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv].contains n && a.size == 6 then
      onlyWhole a[4]! && onlyWhole a[5]!
    else if n == ``HPow.hPow && a.size == 6 then onlyWhole a[4]!
    else if (n == ``Neg.neg || n == ``Inv.inv) && a.size == 3 then onlyWhole a[2]!
    else if n == `Finset.sum || n == `Finset.prod then
      match a.back? with
      | some (.lam _ _ b _) => onlyWhole b
      | _ => false
    else false
  | _, _ => false

/-- The kinds of number in which such a formula says what a reader takes it to say. -/
def plainNumbers : Array Name :=
  #[``Nat, ``Int, ``Rat, `NNRat, `Real, `NNReal, `ENNReal, `EReal, `ENat, `PNat, `Complex, `Cardinal, `Ordinal]

/-- The type and the sides of a relation between such numbers in another kind of number. -/
def hiddenKind? (e : Expr) : Option Expr :=
  let sides : Option (Expr × Array Expr) :=
    if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then some (e.getArg! 0, #[e.getArg! 1, e.getArg! 2])
    else if e.isAppOfArity ``Dvd.dvd 4 then some (e.getArg! 0, #[e.getArg! 2, e.getArg! 3])
    else if e.isAppOfArity `IsUnit 3 || e.isAppOfArity `IsSquare 3 || e.isAppOfArity `IsNilpotent 4 then
      some (e.getArg! 0, #[e.appArg!])
    else none
  match sides with
  | some (ty, xs) =>
    if xs.all onlyWhole && !(xs.size == 2 && xs[0]! == xs[1]!) && !(ty.getAppFn.isConst && plainNumbers.contains ty.getAppFn.constName!) then some ty else none
  | none => none

/-- What a printed formula leaves out. `3 ^ m = -1` in `ZMod n` is true there, and never as it is
printed: each such relation in `e` with the kind of number it is about, as `hidden`, the relation and
the kind, with tabs between. And `∃ U, a ∈ U` does not say that `U` is an open set: each variable
that is said to exist, as `over`, its name and its type. The type is left empty where it depends on
other variables of the formula, which Lean may print there under other names. -/
def hidden (e : Expr) : MetaM (Array String) := do
  let exists? (x : Expr) := x.isAppOfArity ``Exists 2 || x.isAppOfArity `ExistsUnique 2
  if (e.find? fun x => exists? x || (hiddenKind? x).isSome).isNone then return #[]
  let found ← IO.mkRef (#[] : Array String)
  let outer ← getLCtx
  try
    Meta.forEachExpr e fun x => do
      if let some ty := hiddenKind? x then
        let said := s!"hidden\t{(← ppExpr x).pretty}\t{(← ppExpr ty).pretty}"
        found.modify fun a => if a.contains said then a else a.push said
      if exists? x then
        if let .lam name ty _ _ := x.appArg! then
          unless name.hasMacroScopes || name.isAnonymous || (← isProp ty) do
            let kind ← if ty.hasAnyFVar (!outer.contains ·) then pure "" else pure (← ppExpr ty).pretty
            let said := s!"over\t{name}\t{kind}"
            found.modify fun a => if a.contains said then a else a.push said
  catch _ => pure ()
  found.get

/-- The sign or word a statement is built with, on the outside: `Exists`, `Iff`, `∀`, `→`, `LE.le`. -/
def signOf (e : Expr) : MetaM String := do
  match e.consumeMData with
  | .forallE _ t b _ => return if b.hasLooseBVars || !(← isProp t) then "∀" else "→"
  | e => return match e.getAppFn with | .const n _ => n.toString | _ => ""

/-- `x = y` is to be proved for two variables, and all that is known of `x` is known of `y` too and the
other way round, and nothing of the two together: what is claimed is that no two things are like that. -/
def sameOfBoth (target : Expr) : MetaM (Option (String × String)) := do
  let some (_, a, b) := target.consumeMData.eq? | return none
  unless a.isFVar && b.isFVar && a != b do return none
  let (x, y) := (a.fvarId!, b.fvarId!)
  let mut ofX : Array Expr := #[]
  let mut ofY : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == x || d.fvarId == y then continue
    let ty ← instantiateMVars d.type
    match ty.containsFVar x, ty.containsFVar y with
    | true, true => return none
    | true, false => if ← isProp ty then ofX := ofX.push (ty.replaceFVar a b) else return none
    | false, true => if ← isProp ty then ofY := ofY.push ty else return none
    | false, false => continue
  if ofX.isEmpty || ofX.size != ofY.size || !(ofX.all ofY.contains && ofY.all ofX.contains) then return none
  return some ((← x.getUserName).toString, (← y.getUserName).toString)

/-- One goal: its hypotheses and target, pretty-printed by Lean. -/
def goalJson (g : MVarId) : MetaM Json := do
  let some decl := (← getMCtx).findDecl? g
    | return Json.mkObj [
        ("id", toJson g.name.toString), ("tag", Json.null), ("hyps", Json.arr #[]),
        ("target", toJson "?"), ("pretty", toJson "<unknown goal>")]
  withLCtx decl.lctx decl.localInstances do
    let mut hyps : Array Json := #[]
    for ld in decl.lctx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      let tyStr := (← ppExpr ty).pretty
      let isP ← try isProp ty catch _ => pure false
      let mut fields : List (String × Json) := [
        ("name", toJson ld.userName.toString), ("type", toJson tyStr), ("isProp", toJson isP),
        ("traps", toJson (traps ty ++ (← if isP then hidden ty else pure #[]))),
        -- Lean's identity for this hypothesis: two hypotheses may share a name.
        ("fvar", toJson ld.fvarId.name.toString)]
      if let some v := ld.value? then
        let vStr := (← ppExpr (← instantiateMVars v)).pretty
        fields := fields ++ [("value", toJson vStr)]
      hyps := hyps.push (Json.mkObj fields)
    let targetExpr ← instantiateMVars decl.type
    let target := (← ppExpr targetExpr).pretty
    let pretty := (← ppGoal g).pretty
    let tag : Json :=
      if decl.userName.isAnonymous then Json.null else toJson decl.userName.toString
    -- Most goals are statements to prove. Some ask for an object instead (`A ≃ B`: give a
    -- bijection), and calling that a claim that is proved misdescribes it.
    let isP ← try isProp targetExpr catch _ => pure true
    return Json.mkObj [
      ("id", toJson g.name.toString), ("tag", tag), ("hyps", Json.arr hyps),
      ("target", toJson target), ("isProp", toJson isP), ("sign", toJson (← signOf targetExpr)),
      ("same", toJson ((← try sameOfBoth targetExpr catch _ => pure none).map fun (x, y) => #[x, y])),
      ("traps", toJson (traps targetExpr ++ (← hidden targetExpr))), ("pretty", toJson pretty)]

def goalsJson (ctx : ContextInfo) (goals : List MVarId) : IO (Array Json) :=
  ctx.runMetaM {} (goals.toArray.mapM goalJson)

/-- Constants appearing in the proof terms assigned to `goals` (under `ctx`'s metavariable context). -/
def usedConstants (ctx : ContextInfo) (goals : List MVarId) : IO (Array Name) :=
  ctx.runMetaM {} do
    let mut seen : NameSet := {}
    for g in goals do
      let e ← instantiateMVars (mkMVar g)
      for c in e.getUsedConstants do
        seen := seen.insert c
    return seen.toList.toArray

/-- What a rule of inference does, read off the form of its statement and not off its name, so that
an induction principle stated for a type of one's own is known for one too. -/
structure Form where
  /-- The premises that establish the very claim the rule is used on, each with its place among the
  arguments, how many induction hypotheses it offers and how much it is given in all: `zero`, 0, 0
  and `succ`, 1, 2 for `Nat.rec`. -/
  premises : Array (Name × Nat × Nat × Nat) := #[]
  /-- An induction hypothesis holds under a condition, as in `∀ m, m < n → P m`. -/
  guarded : Bool := false
  /-- The places of the arguments the claim is about: what an induction or a case split is on. -/
  on : Array Nat := #[]
  /-- It proves a claim by refuting the claim's negation. -/
  refutes : Bool := false
  /-- It proves any claim whatever: its premises contradict each other. -/
  anything : Bool := false
  /-- It is a constructor: its premises are the parts of what the claim says. -/
  builds : Bool := false
  deriving Inhabited

def formOf (c : Name) : MetaM Form := do
  let some ci := (← getEnv).find? c | return {}
  let builds := ci matches .ctorInfo _
  forallTelescope ci.type fun xs claim => do
    let motive := claim.getAppFn
    unless motive.isFVar && xs.contains motive do return { builds }
    unless (← inferType motive).getForallBody.isSort do return { builds }
    let about := claim.getAppArgs
    let mut form : Form := { builds }
    let mut mentioned := false
    for x in xs, i in [0:xs.size] do
      if x == motive then continue
      let ty := (← inferType x).consumeMData
      let isNot (e : Expr) : Bool := e.isAppOfArity ``Not 1 && e.appArg! == claim
      match ty with
      | .forallE _ d b _ => if isNot d && b.isConstOf ``False then form := { form with refutes := true }
      | _ => if ty.isAppOfArity ``Not 1 && isNot ty.appArg! then form := { form with refutes := true }
      if ty.containsFVar motive.fvarId! then mentioned := true
      -- `r a b → r b c → r a c`: what speaks of the very things the claim is about is a fact that is
      -- handed in, not one of the cases the claim is broken into.
      let handedIn (args : Array Expr) : Bool :=
        args.any fun a => about.any fun t => t.isFVar && a.containsFVar t.fvarId!
      let found? ← forallTelescope ty fun ys b => do
        unless b.getAppFn == motive do return none
        if handedIn b.getAppArgs then return some none
        let mut ihs := 0
        let mut guarded := false
        for y in ys do
          let yty ← inferType y
          if yty.getForallBody.getAppFn == motive then
            ihs := ihs + 1
            if ← forallTelescope yty fun zs _ => zs.anyM fun z => do isProp (← inferType z) then guarded := true
        return some (some (ihs, guarded, ys.size))
      match found? with
      | none => pure ()
      | some none => return { builds }
      | some (some (ihs, guarded, arity)) =>
        form := { form with
          premises := form.premises.push ((← x.fvarId!.getUserName), i, ihs, arity), guarded := form.guarded || guarded }
    return { form with
      on := (Array.range xs.size).filter (fun i => about.contains xs[i]!), anything := !mentioned }

/-- What is kept while one command is read. -/
structure Known where
  forms : NameMap Form := {}
  /-- The goals that the `by` blocks of the command set out to prove. -/
  blocks : NameSet := {}
  deriving Inhabited

abbrev AskM := StateT Known MetaM

/-- `formOf`, asked once for each constant. -/
def knownForm (c : Name) : AskM Form := do
  if let some form := (← get).forms.find? c then return form
  let form ← (try formOf c catch _ => pure {} : MetaM Form)
  modify fun s => { s with forms := s.forms.insert c form }
  return form

/-- Rules that only carry a proof over: the proof is the argument at this place. -/
def carried : Name → Option Nat
  | ``Eq.mpr | ``Eq.mp | ``cast => some 3
  | ``id => some 1
  | _ => none

def shortly (e : Expr) : MetaM Json := do
  let said := (← ppExpr (← instantiateMVars e)).pretty
  return if said.length > 400 then Json.null else toJson said

/-- What `headRule` finds: the rule, and those by which the facts named on the way in are proved. -/
structure Head where
  rule : List (String × Json) := []
  facts : Array Json := #[]

/-- The goals still open inside a term. -/
def openIn (e : Expr) : MetaM (Array String) := do
  if !e.hasExprMVar then return #[]
  return (← getMVarsNoDelayed e).map (·.name.toString)

/-- Among the arguments of a rule, a refutation written out: `fun h : p => …`, which assumes `p` and
arrives at `False`, or is to. Gives `p`, and how many of the other arguments are something of this
proof too: a fact of the goal, or what is still to be proved. -/
def refuting? (f : Expr) (args : Array Expr) : MetaM (List (String × Json)) := do
  let info ← getFunInfoNArgs f args.size
  let mut found : Option Expr := none
  let mut others := 0
  for a in args, i in [0:args.size] do
    unless (info.paramInfo[i]?.map (·.isExplicit)).getD true do continue
    let ty ← instantiateMVars (← inferType a)
    unless ← isProp ty do continue
    let a := a.consumeMData
    let stillOpen ← match a.getAppFn with
      | .mvar m => pure ((← getDelayedMVarAssignment? m).isSome || !(← m.isAssigned))
      | _ => pure false
    let refuted? : Option Expr := match ← whnfR ty with
      | .forallE _ d b _ => if b.isConstOf ``False then some d else none
      | t => if t.isAppOfArity ``Not 1 then some t.appArg! else none
    match refuted? with
    | some p =>
      if (a.isLambda || stillOpen) && found.isNone && (← isProp p) then found := some p
      else if a.hasFVar || a.hasExprMVar then others := others + 1
    | none => if a.hasFVar || a.hasExprMVar then others := others + 1
  let some p := found | return []
  return [("refuting", Json.mkObj [("assumes", ← shortly p), ("others", toJson others)])]

/-- `k` and 3 for the natural number `k + 3`, whether written so or as `k.succ.succ.succ`. -/
partial def countedOn (e : Expr) : Expr × Nat :=
  if e.isAppOfArity ``Nat.succ 1 then
    let (k, n) := countedOn e.appArg!
    (k, n + 1)
  else if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Nat then
    match (e.getArg! 5).nat? with
    | some more => let (k, n) := countedOn (e.getArg! 4); (k, n + more)
    | none => (e, 0)
  else (e, 0)

/-- `k + 1` for `Nat.succ k`, as everybody writes it. -/
partial def asWritten (e : Expr) : Expr :=
  e.replace fun e =>
    if e.isConstOf ``Nat.zero then some (toExpr 0)
    else if e.isAppOfArity ``Nat.succ 1 then
      let (k, n) := countedOn e
      some (if k.isConstOf ``Nat.zero || k.nat? == some 0 then toExpr n else mkNatAdd (asWritten k) (toExpr n))
    else none

/-- What is known of one case: what it says, or that it is about something for which there is no name;
and `n` and `0` where it says `n = 0`. -/
structure Case where
  said : Array Json := #[Json.null]
  unnamed : Bool := false
  same : Option (Expr × Expr) := none

/-- What holds in each of the cases a rule distinguishes: the statement that it hands to the case, `p` and
`¬p`, or what the thing taken apart is there, `n = 0` and `n = k + 1`. Where `k` has no name, or the name `n`
too, `n ≥ 1` is said instead, and `l ≠ []` for the case beside `l = []`. Null where it cannot be said. -/
def casesOf (c : Name) (us : List Level) (form : Form) (args : Array Expr) : MetaM (Array Json) := do
  let some ci := (← getEnv).find? c | return #[]
  let isMatch := (← getMatcherInfo? c).isSome
  let mut found : Array Case := #[]
  for (_, i, _, arity) in form.premises do
    let some a := args[i]? | return #[]
    let case ← forallBoundedTelescope (← instantiateMVars (← inferType a)) arity fun ys _ => do
      if ys.size < arity then return ({}, none)
      -- The premise proves `P (k + 1)`, by the statement of the rule for `P n`: there `n` is `k + 1`.
      let about : Array (Expr × Expr) ←
        forallTelescope (ci.type.instantiateLevelParams ci.levelParams us) fun xs claim => do
          let some x := xs[i]? | return #[]
          if args.size < xs.size then return #[]
          let given := args.extract 0 xs.size
          forallBoundedTelescope (← inferType x) arity fun zs b => do
            if zs.size != ys.size then return #[]
            return (claim.getAppArgs.zip b.getAppArgs).map fun (t, v) =>
              (t.replaceFVars xs given, v.replaceFVars (xs ++ zs) (given ++ ys))
      if let some y := ys[0]? then
        let mut rest ← instantiateMVars (← inferType y)
        let holds ← isProp rest
        -- `match n with …` hands `h : n ≤ 3` on to every case, as `0 ≤ 3`: that is not what the case is.
        if holds && !about.any (·.2 == y) then
          -- `rcases h with h | h | h` for `h : p ∨ q ∨ r` is a split within a split.
          let mut said : Array Json := #[]
          while c.getPrefix == ``Or && rest.isAppOfArity ``Or 2 do
            said := said.push (← shortly rest.appFn!.appArg!)
            rest := rest.appArg!
          return ({ said := said.push (← shortly rest) }, none)
      -- `match a, b with …` takes several things apart at once.
      let things ← if isMatch then about.filterM fun (t, _) => return !(← isProof t) else pure (about.toList.getLast?.toArray)
      let #[(whole, value)] := things | return ({}, none)
      if ← isProof whole then return ({}, none)
      let name ← match whole with
        | .fvar x => x.getUserName
        | _ => pure .anonymous
      if name.hasMacroScopes || value.isFVar then return ({}, none)
      let nameless (y : Expr) : MetaM Bool := do
        let given ← y.fvarId!.getUserName
        return given.hasMacroScopes || given == name
      let (k, n) := countedOn value
      if n > 0 && ys.contains k then
        if ← nameless k then return ({}, some (← mkAppM ``GE.ge #[whole, toExpr n]))
      let own := ys.filter fun y => value.containsFVar y.fvarId!
      if ← own.anyM nameless then return ({ unnamed := true }, none)
      let value := asWritten value
      return ({ said := #[← shortly (← mkEq whole value)], same := if own.isEmpty then some (whole, value) else none }, none)
    -- What has no name of the case's own in it is written as it is outside, where `n` is still `n`.
    found := found.push (← match case with
      | (_, some e) => do pure { said := #[← shortly e] : Case }
      | (case, none) => pure case)
  if let #[one, two] := found then
    if let (some (whole, value), true) := (one.same, two.unnamed) then
      return one.said.push (← shortly (← mkAppM ``Ne #[whole, value]))
    if let (true, some (whole, value)) := (one.unnamed, two.same) then
      return #[← shortly (← mkAppM ``Ne #[whole, value])] ++ two.said
  return found.flatMap (·.said)

/-- The rule by which the term `e` proves the claim of a goal: the first one on the way in, past what
is only assumed (`fun h => …`), named (`have`), carried over (a rewrite) or taken apart (`⟨x, hx⟩`).
`assumes`: the statements assumed on the way; `negated`: what is then proved is `False`; `inside`: it
is a rule by which a `by` block within the term proves the claim. Empty where the step leaves the
claim open, or proves it by a fact of the goal. -/
partial def headRule (e : Expr) (assumed : Array Json := #[]) (inside : Bool := false) (depth : Nat := 0) :
    AskM Head := do
  if depth > 60 then return {}
  let e := e.consumeMData
  let args := e.getAppArgs
  let into (n : Name) (bi : BinderInfo) (t b : Expr) (rest : Array Expr) (assumed : Array Json) : AskM Head :=
    fun s => withLocalDecl n bi t fun x => (headRule (mkAppN (b.instantiate1 x) rest) assumed inside (depth + 1)).run s
  -- `have h : t := v; b`: on into `b`; how `v` proves `t` is kept beside it.
  let named (n : Name) (t v b : Expr) (rest : Array Expr) : AskM Head := do
    let fact ← if (← isProp t) && depth < 6 then headRule v (depth := depth + 20) else pure {}
    let found ← into n .default t b rest assumed
    return if fact.rule.isEmpty then found
      else { found with facts := #[Json.mkObj (("fact", toJson n.toString) :: fact.rule)] ++ found.facts }
  match e.getAppFn.consumeMData with
  | .lam n t b bi =>
    match args[0]? with
    | none =>
      let assumed ← if ← isProp t then pure (assumed.push (← shortly t)) else pure assumed
      into n bi t b #[] assumed
    | some a =>
      if a.isFVar then headRule (mkAppN (b.instantiate1 a) args[1:]) assumed inside (depth + 1)
      else named n t a b args[1:]
  | .letE n t v b _ => named n t v b args
  | .mvar m =>
    let within := inside || (depth > 0 && (← get).blocks.contains m.name)
    if let some v ← getExprMVarAssignment? m then return ← headRule (v.beta args) assumed within (depth + 1)
    -- What a tactic leaves open below an `intro` hangs on a goal of its own.
    if let some d ← getDelayedMVarAssignment? m then
      return ← fun s => d.mvarIdPending.withContext do
        (headRule (mkMVar d.mvarIdPending) assumed within (depth + 1)).run s
    return { rule := ← negated assumed e }
  | .const c us =>
    if c == `letFun && args.size ≥ 4 then
      if let .lam n t b _ := (← instantiateMVars args[3]!).consumeMData then return ← named n t args[2]! b args[4:]
    if let some i := carried c then
      if h : i < args.size then return ← headRule (mkAppN args[i] args[i+1:]) assumed inside (depth + 1)
    let form ← knownForm c
    -- One premise and no induction hypothesis: something is taken apart or substituted, no more.
    if form.premises.size == 1 && form.premises[0]!.2.2.1 == 0 && !form.refutes then
      if h : form.premises[0]!.2.1 < args.size then
        return ← headRule args[form.premises[0]!.2.1] assumed inside (depth + 1)
    let some ci := (← getEnv).find? c | return {}
    let args ← args.mapM instantiateMVars
    let mut out : List (String × Json) := [("by", toJson c.toString), ("given", toJson args.size)]
    if inside then out := out ++ [("inside", toJson true)]
    unless form.premises.isEmpty do
      out := out ++ [("premises", toJson (form.premises.map fun (n, _, ihs, _) => (n.toString, ihs)))]
      if form.premises.size > 1 && form.premises.all (·.2.2.1 == 0) then
        out := out ++ [("cases", Json.arr (← try casesOf c us form args catch _ => pure #[]))]
    if form.guarded then out := out ++ [("guarded", toJson true)]
    if form.refutes then out := out ++ [("refutes", toJson true)]
    if form.anything then out := out ++ [("anything", toJson true)]
    if form.builds then out := out ++ [("builds", toJson true)]
    let mut on : Array Json := #[]
    for i in form.on do
      if h : i < args.size then
        let ty ← inferType args[i]
        on := on.push <| Json.mkObj
          [("term", ← shortly args[i]), ("type", ← shortly ty), ("isProof", toJson (← isProp ty))]
    unless on.isEmpty do out := out ++ [("on", Json.arr on)]
    if c == ``Iff.mp || c == ``Iff.mpr then
      if h : 2 < args.size then
        if let .const l _ := args[2].getAppFn.consumeMData then out := out ++ [("via", toJson l.toString)]
    out := out ++ (← refuting? e.getAppFn args)
    -- Which of the goals left open belongs to which argument.
    let names := ci.type.getForallBinderNames.toArray
    let mut still : Array Json := #[]
    for a in args, i in [0:args.size] do
      let ids ← openIn a
      unless ids.isEmpty do still := still.push (toJson ((names[i]?.getD .anonymous).toString, ids))
    if c == ``Exists.intro then
      let mut given : Array Json := #[]
      let mut x := mkAppN e.getAppFn args
      while x.isAppOfArity ``Exists.intro 4 && !(x.getArg! 2).hasExprMVar do
        -- `∃ x, ∃ (_ : p x), q x`: the second thing given is the proof of a part of the claim.
        unless ← isProof (x.getArg! 2) do given := given.push (← shortly (x.getArg! 2))
        x := (x.getArg! 3).consumeMData
      -- `∃ a ∈ A, ∃ b ∈ B, a + b = n`: the second thing given comes after what is shown of the first.
      let mut y := x
      while y.isAppOfArity ``And.intro 4 do
        y := (y.getArg! 3).consumeMData
        while y.isAppOfArity ``Exists.intro 4 && !(y.getArg! 2).hasExprMVar do
          unless ← isProof (y.getArg! 2) do given := given.push (← shortly (y.getArg! 2))
          y := (y.getArg! 3).consumeMData
      out := out ++ [("witness", Json.arr given), ("object", toJson (!(← isProof (args[2]?.getD e))))]
      -- `⟨x, ?_, ?_⟩` for `∃! x, p x`: that `x` has the property, and that nothing else has it.
      if x.isAppOfArity ``And.intro 4 then
        still := still ++ #[toJson ("left", ← openIn (x.getArg! 2)), toJson ("right", ← openIn (x.getArg! 3))]
    unless still.isEmpty do out := out ++ [("open", Json.arr still)]
    return { rule := (← negated assumed e) ++ out }
  | f =>
    let refuted ← if f.isFVar then refuting? f (← args.mapM instantiateMVars) else pure []
    return { rule := (← negated assumed e) ++ refuted }
where
  negated (assumed : Array Json) (e : Expr) : MetaM (List (String × Json)) := do
    if assumed.isEmpty then return []
    let ty ← whnfR (← instantiateMVars (← inferType e))
    return ("assumes", Json.arr assumed) :: if ty.isConstOf ``False then [("negated", toJson true)] else []

/-- Whether an induction hypothesis is used anywhere in what `e`, the finished proof, makes of the
premises of the induction at its head. None if there is no telling. -/
partial def usesHypothesis? (e : Expr) (depth : Nat := 0) : AskM (Option Bool) := do
  if depth > 60 then return none
  let e := e.consumeMData
  let args := e.getAppArgs
  let into (n : Name) (bi : BinderInfo) (t b : Expr) (rest : Array Expr) : AskM (Option Bool) :=
    fun s => withLocalDecl n bi t fun x => (usesHypothesis? (mkAppN (b.instantiate1 x) rest) (depth + 1)).run s
  match e.getAppFn.consumeMData with
  | .lam n t b bi =>
    match args[0]? with
    | none => into n bi t b #[]
    | some a => usesHypothesis? (mkAppN (b.instantiate1 a) args[1:]) (depth + 1)
  | .letE n t _ b _ => into n .default t b args
  | .const c _ =>
    if let some i := carried c then
      if h : i < args.size then return ← usesHypothesis? (mkAppN args[i] args[i+1:]) (depth + 1)
    let form ← knownForm c
    let some ci := (← getEnv).find? c | return none
    let mut known := false
    for (_, i, ihs, _) in form.premises do
      if ihs == 0 then continue
      let some premise := args[i]? | return none
      let some hypotheses ← forallTelescope ci.type (fun xs claim => do
        let some x := xs[i]? | return none
        let motive := claim.getAppFn
        forallTelescope (← inferType x) fun ys _ => do
          return some (← ys.mapM fun y => return (← inferType y).getForallBody.getAppFn == motive)) | return none
      let mut body := premise.consumeMData
      for isHypothesis in hypotheses do
        let .lam _ _ b _ := body | return none
        if isHypothesis && b.hasLooseBVar 0 then return some true
        body := b.consumeMData
      known := true
    return if known then some false else none
  | _ => return none

/-- Kinds of syntax that only hold other tactics together: what they do is said at those. -/
def holdsTogether (k : SyntaxNodeKind) : Bool :=
  #[`null, `by, `Lean.cdot, `Lean.cdotTk, `Lean.Parser.Term.byTactic, `Lean.Parser.Tactic.tacticSeq,
    `Lean.Parser.Tactic.tacticSeq1Indented, `Lean.Parser.Tactic.tacticSeqBracketed, `Lean.Parser.Tactic.paren,
    `Lean.Parser.Tactic.«tactic_<;>_», `ident, `Lean.binderIdent, `Lean.Parser.Term.hole, `Lean.calcSteps].contains k

/-- For each goal a tactic took up: the rule by which this tactic proves its claim, and those by
which it proves the facts it names. `final`: Lean's record at the end of the whole block, where
nothing is open any more. -/
def rulesJson (ctx : ContextInfo) (goals : List MVarId) (final : MetavarContext) : StateT Known IO (Array Json) :=
  fun known => ctx.runMetaM {} <| StateT.run (s := known) do
    let mut out : Array Json := #[]
    for g in goals do
      let some decl := (← getMCtx).findDecl? g | continue
      unless (← g.isAssigned) || (← g.isDelayedAssigned) do continue
      let found ← fun s => withLCtx decl.lctx decl.localInstances ((headRule (mkMVar g)).run s)
      let mut rule := found.rule
      if (← get).forms.any fun _ f => f.premises.any (·.2.2.1 > 0) then
        if let some (_, premises) := rule.find? (·.1 == "premises") then
          if (premises.getArr?.toOption.getD #[]).any fun p => (p.getArrVal? 1).toOption != some (toJson 0) then
            let used? ← fun s => withMCtx final <| withLCtx decl.lctx decl.localInstances do
              (usesHypothesis? (← instantiateMVars (mkMVar g))).run s
            if let some used := used? then rule := rule ++ [("usesHypothesis", toJson used)]
      unless found.facts.isEmpty do rule := rule ++ [("facts", Json.arr found.facts)]
      unless rule.isEmpty do out := out.push (Json.mkObj (("goal", toJson g.name.toString) :: rule))
    return out

/-- What a term the author wrote holds that is not a direct inference: `fun h => …`, which assumes
something and arrives at `False`, or a rule that refutes, distinguishes cases or is an induction. -/
def indirect? (ctx : ContextInfo) (ti : TermInfo) : StateT Known IO (Option Json) :=
  fun known => ctx.runMetaM ti.lctx <| StateT.run (s := known) do
    if ti.stx.getKind == ``Lean.Parser.Term.fun then
      let assumes? ← lambdaTelescope (← instantiateMVars ti.expr) fun xs b => do
        unless (← whnfR (← inferType b)).isConstOf ``False do return none
        for x in xs.reverse do
          let ty ← inferType x
          if ← isProp ty then return some (← shortly ty)
        return none
      return assumes?.map fun p => Json.mkObj [("assumes", p)]
    let .const c _ := ti.expr.getAppFn.consumeMData | return none
    -- `x ⊔ y` has the form of a case split, `α → α → α`, and proves nothing: only proofs are asked about.
    unless ← forallTelescope (← instantiateMVars (← inferType ti.expr)) fun _ claim => isProp claim do return none
    let form ← knownForm c
    if form.refutes || form.premises.size > 1 || form.premises.any (·.2.2.1 > 0) then
      return some <| Json.mkObj [("by", toJson c.toString), ("refutes", toJson form.refutes),
        ("premises", toJson (form.premises.map fun (n, _, ihs, _) => (n.toString, ihs)))]
    return none

/-- The goals that the `by` blocks in a tree of Lean's record set out to prove. -/
partial def blocksIn (t : InfoTree) (found : NameSet := {}) : NameSet :=
  match t with
  | .context _ t => blocksIn t found
  | .hole _ => found
  | .node info children =>
    let found := match info with
      | .ofTacticInfo ti => if ti.stx.getKind == `by || ti.stx.getKind == ``Lean.Parser.Term.byTactic
          then ti.goalsBefore.foldl (fun s g => s.insert g.name) found else found
      | _ => found
    children.foldl (fun found c => blocksIn c found) found

def tryIO (x : IO α) (dflt : α) : IO α := do
  try x catch _ => pure dflt

/-- The term Lean elaborated for exactly this piece of syntax, in a tree or below it. -/
partial def termAt? (stx : Syntax) (ctx? : Option ContextInfo) :
    InfoTree → Option (ContextInfo × TermInfo)
  | .context pc t => termAt? stx (pc.mergeIntoOuter? ctx?) t
  | .hole _ => none
  | .node info children =>
    let here : Option (ContextInfo × TermInfo) :=
      match info, ctx? with
      | .ofTermInfo ti, some ctx =>
        if ti.stx.getPos? == stx.getPos? && ti.stx.getTailPos? == stx.getTailPos? then
          some (ctx, ti)
        else none
      | _, _ => none
    match here with
    | some found => some found
    | none => children.findSome? (termAt? stx (info.updateContext? ctx?))

/-- What a link of a calc chain states, as Lean elaborated it: `_ < f n` written out in
full, with the arithmetic in it that is not what it looks like. It is read off the term
that justifies the link (`found`), which Lean elaborates against the link's relation. -/
def linkStatement (mctx : MetavarContext) (found : ContextInfo × TermInfo) :
    IO (List (String × Json)) :=
  ({ found.1 with mctx := mctx }).runMetaM found.2.lctx do
    let ty ← match found.2.expectedType? with
      | some t => pure t
      | none => inferType found.2.expr
    let e ← instantiateMVars ty
    let isP ← try isProp e catch _ => pure false
    if isP then
      return [("states", toJson (← ppExpr e).pretty), ("statesTraps", toJson (traps e ++ (← hidden e)))]
    else
      return []

structure St where
  nodes : Array Json := #[]
  consts : NameSet := {}
  known : Known := {}
  /-- By the number of a tactic: what the author's own terms in it hold that is not direct. -/
  indirect : Array (Nat × Json) := #[]

abbrev M := StateT St IO

/-- Asks a question that needs `Known`, and goes on without the answer if Lean cannot give it. -/
def asking (x : StateT Known IO α) (dflt : α) : M α := do
  let known := (← get).known
  let (a, known) ← tryIO (x.run known) (dflt, known)
  modify fun s => { s with known }
  return a

/-- Walk an info tree, recording every user-written tactic with its goals. `final?`: Lean's record
of the goals at the end of the outermost tactic block around, where all of them are closed. -/
partial def walk (fm : FileMap) (cmd : Nat) (ctx? : Option ContextInfo) (parent : Option Nat)
    (final? : Option MetavarContext := none) : InfoTree → M Unit
  | .context pc t => walk fm cmd (pc.mergeIntoOuter? ctx?) parent final? t
  | .hole _ => pure ()
  | .node info children => do
    let mut parent' := parent
    let mut final? := final?
    match info, ctx? with
    | .ofTermInfo ti, some ctx =>
      if let (some id, some final) := (parent, final?) then
        if isOriginal ti.stx then
          if let some found ← asking (indirect? { ctx with mctx := final } ti) none then
            modify fun s => { s with indirect := s.indirect.push (id, found) }
    | .ofTacticInfo ti, some ctx =>
      if isOriginal ti.stx then
        if let some pos := posJson fm ti.stx then
          let before ← tryIO (goalsJson { ctx with mctx := ti.mctxBefore } ti.goalsBefore) #[]
          let after ← tryIO (goalsJson { ctx with mctx := ti.mctxAfter } ti.goalsAfter) #[]
          let used ← tryIO (usedConstants { ctx with mctx := ti.mctxAfter } ti.goalsBefore) #[]
          if final?.isNone then final? := some ti.mctxAfter
          let rules ← if holdsTogether ti.stx.getKind then pure #[]
            else asking (rulesJson { ctx with mctx := ti.mctxAfter } ti.goalsBefore (final?.getD ti.mctxAfter)) #[]
          let id := (← get).nodes.size
          let node := Json.mkObj [
            ("id", toJson id), ("cmd", toJson cmd), ("parent", toJson parent),
            ("kind", toJson ti.stx.getKind.toString), ("pos", pos),
            ("goalsBefore", Json.arr before), ("goalsAfter", Json.arr after),
            ("used", toJson (used.map (·.toString))), ("rules", Json.arr rules)]
          modify fun s =>
            { s with nodes := s.nodes.push node, consts := used.foldl (·.insert ·) s.consts }
          parent' := some id
          -- Lean keeps no tactic record for the individual steps of a `calc` chain,
          -- only for the tactic blocks inside them. Record where each step is in the
          -- source so the chain can be shown step by step. These carry no goals.
          if ti.stx.getKind == `Lean.calcSteps then
            for step in #[ti.stx[0]] ++ ti.stx[1].getArgs do
              let k := step.getKind
              if k == `Lean.calcFirstStep || k == `Lean.calcStep then
                if let some stepPos := posJson fm step then
                  let stepId := (← get).nodes.size
                  -- `_ < b := proof`: the proof is elaborated against the relation the link
                  -- states. A chain may start from a bare term, which has no proof and states none.
                  let proof? : Option Syntax :=
                    if k == `Lean.calcStep then some step[2]
                    else if step[1].getNumArgs == 2 then some step[1][1] else none
                  let found? := proof?.bind fun proof =>
                    children.findSome? (termAt? proof (info.updateContext? (some ctx)))
                  let stated ← match found? with
                    | some found => tryIO (linkStatement ti.mctxAfter found) []
                    | none => pure []
                  let stepNode := Json.mkObj <| [
                    ("id", toJson stepId), ("cmd", toJson cmd), ("parent", toJson (some id)),
                    ("kind", toJson k.toString), ("pos", stepPos),
                    ("goalsBefore", Json.arr #[]), ("goalsAfter", Json.arr #[]),
                    ("used", Json.arr #[]), ("synthetic", toJson true)] ++ stated
                  modify fun s => { s with nodes := s.nodes.push stepNode }
    | _, _ => pure ()
    let ctx' := info.updateContext? ctx?
    for c in children do
      walk fm cmd ctx' parent' final? c

/-- The command syntax at the root of a top-level info tree. -/
partial def topCommand? : InfoTree → Option Syntax
  | .context _ t => topCommand? t
  | .node (.ofCommandInfo ci) _ => some ci.stx
  | _ => none

/-- For a declaration command: the inner kind (`theorem`, `def`, `example`, ...) and the name as written. -/
def declHeader (stx : Syntax) : String × Option String :=
  if stx.getKind == `Lean.Parser.Command.declaration then
    let inner := stx[1]
    let name? := (inner.find? (·.getKind == `Lean.Parser.Command.declId)).map (·[0].getId.toString)
    (inner.getKind.toString, name?)
  else
    (stx.getKind.toString, none)

/-- For a declaration written `... := body`: the body. Knowing where it starts, and
whether it is a `by` block, tells a tactic proof from a term that merely contains
tactic blocks, whose goals are not the theorem's. -/
def declBody? (stx : Syntax) : Option Syntax :=
  if stx.getKind == `Lean.Parser.Command.declaration then
    (stx[1].find? (·.getKind == `Lean.Parser.Command.declValSimple)).map (·[1])
  else
    none

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let ctx : Core.Context := { fileName := "<prooflens>", fileMap := default }
  let (a, _) ← x.toIO ctx { env := env }
  return a

def ppType (e : Expr) : CoreM String :=
  (do return (← ppExpr e).pretty : MetaM String).run'

/-- What the proofs of this file rest on without its being proved. Lean accepts a theorem that
uses a lemma whose own proof failed or says `sorry`, and reports nothing at the theorem. -/
structure Rests where
  /-- Statements used, directly or through others, that are themselves not proved. -/
  unproved : NameSet := {}
  /-- Axioms used, other than the three that ordinary mathematics in Lean is built on. -/
  axioms : NameSet := {}
  /-- The term itself has a gap (`sorry`, or an error Lean went on from). -/
  gap : Bool := false
  /-- The gap is one Lean put there itself, to go on after an error. -/
  failed : Bool := false

def Rests.join (a b : Rests) : Rests :=
  { unproved := b.unproved.foldl (·.insert ·) a.unproved
    axioms := b.axioms.foldl (·.insert ·) a.axioms, gap := a.gap || b.gap
    failed := a.failed || b.failed }

/-- What the gap in a declaration itself comes from. Its message can be missing: a file may
switch off the warning about `sorry`, or swallow the report with `#guard_msgs (drop error)`. -/
def gapKind (gap failed : Bool) : Json :=
  if !gap then Json.null else if failed then "error" else "sorry"

def Rests.json (r : Rests) (gap : Json) : Json :=
  let names (s : NameSet) := toJson (s.toList.map fun n => ((privateToUserName? n).getD n).toString)
  Json.mkObj [("unproved", names r.unproved), ("axioms", names r.axioms), ("gap", gap)]

structure RestsSt where
  seen : NameMap Rests := {}
  /-- When to stop asking about imported statements. Lean versions that do not keep the
  answer ready walk through the whole library for each of them. -/
  deadline : Nat := 0

def failedIn (ci : ConstantInfo) : Bool :=
  ci.type.hasSyntheticSorry || (ci.value? (allowOpaque := true)).any (·.hasSyntheticSorry)

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- What the statement `c` contributes to a proof that uses it. -/
partial def restsOf (env : Environment) (c : Name) : StateT RestsSt CoreM Rests := do
  if c == ``sorryAx then return { gap := true }
  if standardAxioms.contains c then return {}
  if let some r := (← get).seen.find? c then return r
  modify fun s => { s with seen := s.seen.insert c {} }  -- an inductive type and its constructors
  let r ← if (env.getModuleIdxFor? c).isSome then imported c else inFile c
  modify fun s => { s with seen := s.seen.insert c r }
  return r
where
  imported (c : Name) : StateT RestsSt CoreM Rests := do
    if (← IO.monoMsNow) > (← get).deadline then return {}
    let axs ← (collectAxioms c : CoreM (Array Name))
    let own := axs.filter fun a => a != ``sorryAx && !standardAxioms.contains a
    return { unproved := if axs.contains ``sorryAx then ({} : NameSet).insert c else {}
             axioms := own.foldl (·.insert ·) {} }
  inFile (c : Name) : StateT RestsSt CoreM Rests := do
    let some ci := env.find? c | return {}
    if ci matches .axiomInfo _ then return { axioms := ({} : NameSet).insert c }
    let ctors := match ci with | .inductInfo v => v.ctors.toArray | _ => #[]
    let mut r : Rests := { failed := failedIn ci }
    for n in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ ctors do
      r := r.join (← restsOf env n)
    if r.gap then
      if let some owner ← writtenAs c then
        return { r with unproved := r.unproved.insert owner, gap := false, failed := false }
    return r
  /-- A gap in a declaration the user wrote is that declaration's; one in a helper Lean made
  (`foo._proof_1`, `foo.eq_1`) belongs to what the helper was made for. -/
  writtenAs : Name → CoreM (Option Name)
    | .anonymous => return none
    | n => do if (← findDeclarationRanges? n).isSome then return some n else writtenAs n.getPrefix

/-- For a declaration of this file: the rest of what it stands on, itself left out. -/
def restsJson (env : Environment) (c : Name) : StateT RestsSt CoreM Json := do
  let r ← restsOf env c
  let failed := (env.find? c).any failedIn
  return { r with unproved := r.unproved.erase c }.json (gapKind (r.gap || r.unproved.contains c) failed)

def newRests : IO RestsSt := return { deadline := (← IO.monoMsNow) + 10000 }

/-- Declarations added by this file, with Lean's own pretty-printed statement. -/
def declsJson (env : Environment) : IO (Array Json) :=
  runCore env do
    let mut out : Array Json := #[]
    let mut rests ← newRests
    for (n, ci) in env.constants.map₂.toList do
      let some r ← findDeclarationRanges? n | continue
      let kind := match ci with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quot"
      let ty ← try ppType ci.type catch _ => pure "?"
      let sig ← try
          (do return (← PrettyPrinter.ppSignature n).fmt.pretty : MetaM String).run'
        catch _ => pure ""
      let doc ← findDocString? env n
      let shown := (privateToUserName? n).getD n
      let (standsOn, rests') ← (restsJson env n).run rests
      rests := rests'
      out := out.push <| Json.mkObj [
        ("rests", standsOn),
        ("name", toJson shown.toString), ("kind", toJson kind),
        ("type", toJson ty), ("signature", toJson sig), ("doc", toJson doc),
        ("line", toJson r.range.pos.line), ("col", toJson r.range.pos.column),
        ("endLine", toJson r.range.endPos.line), ("endCol", toJson r.range.endPos.column)]
    return out

/-- Statements of the theorems and axioms that proofs in this file relied on. -/
def constsJson (env : Environment) (names : NameSet) : IO Json :=
  runCore env do
    let mut fields : List (String × Json) := []
    for n in names.toList do
      let some ci := env.find? n | continue
      let isFact := match ci with
        | .thmInfo _ => true
        | .axiomInfo _ => true
        | _ => false
      if isFact then
        let ty ← try ppType ci.type catch _ => pure "?"
        -- Typeclass instances are plumbing, not lemmas a reader should be told about.
        let inst := Meta.isInstanceCore env n
        fields := (n.toString, Json.mkObj [("type", toJson ty), ("isInstance", toJson inst)]) :: fields
    return Json.mkObj fields

/-- The finished terms of a command that Lean does not keep as a declaration: of its
outermost terms and tactic blocks, with the environment holding the helpers made for them. -/
partial def finishedTerms (ctx? : Option ContextInfo) (inTerm : Bool) :
    InfoTree → StateT (Array (Environment × Expr)) IO Unit
  | .context pc t => finishedTerms (pc.mergeIntoOuter? ctx?) inTerm t
  | .hole _ => pure ()
  | .node info children => do
    let mut inTerm := inTerm
    match info, ctx? with
    | .ofTacticInfo ti, some ctx =>
      let made ← tryIO (({ ctx with mctx := ti.mctxAfter } : ContextInfo).runMetaM {} do
        ti.goalsBefore.toArray.mapM fun g => instantiateMVars (.mvar g)) #[]
      modify (· ++ made.map (ctx.env, ·))
      -- What is tried and given up inside the block is no part of the proof. (With something
      -- left open in the term, as by `let rec`, look at the parts as well.)
      if !made.any (·.hasExprMVar) then return
    | .ofTermInfo ti, some ctx =>
      if !inTerm then
        let e ← tryIO (ctx.runMetaM ti.lctx (instantiateMVars ti.expr)) ti.expr
        modify (·.push (ctx.env, e))
        inTerm := !e.hasExprMVar
    | _, _ => pure ()
    let ctx' := info.updateContext? ctx?
    for c in children do finishedTerms ctx' inTerm c

/-- What an `example` rests on. Lean does not keep it as a declaration, so this goes by its
finished proof. -/
def exampleRests (t : InfoTree) : IO Json := do
  let (_, terms) ← (finishedTerms none false t).run #[]
  let mut r : Rests := {}
  for (env, e) in terms do
    r := { r with failed := r.failed || e.hasSyntheticSorry }
    let step (r : Rests) (n : Name) : StateT RestsSt CoreM Rests := return r.join (← restsOf env n)
    let (r', _) ← runCore env do (e.getUsedConstants.toList.foldlM step r).run (← newRests)
    r := r'
  return r.json (gapKind r.gap r.failed)

/-- The options a project sets for a file, as Lake reports them, restricted to options
that exist once the file's imports are loaded. Lake marks an option that may be absent
with a `weak.` prefix; here every unknown option is dropped, so that a project setting
never stops a file from being read. -/
def projectOptions (setup : ModuleSetup) : IO Options := do
  let decls ← getOptionDecls
  let mut opts : Options := {}
  for (name, val) in setup.options.toOptions do
    let name := name.replacePrefix `weak Name.anonymous
    if (decls.find? name).isSome then
      opts := opts.set name val
  return opts

/-- What a header imports, for telling whether two of them import the same. -/
def importsOf (header : HeaderSyntax) : String :=
  s!"{header.isModule} {repr header.imports}"

/-- `setupFile?`: for a file inside a Lake project, what `lake setup-file` printed for
it: the module's name, where its imports were built, and the project's options.
`loaded?`: imports that are loaded already, and the environment they gave. False, with nothing
written, if the file imports something else. -/
unsafe def run (input output : System.FilePath) (setupFile? : Option System.FilePath)
    (loaded? : Option (String × Environment) := none) : IO Bool := do
  if loaded?.isNone then
    enableInitializersExecution
    initSearchPath (← findSysroot)
  let src ← IO.FS.readFile input
  let inputCtx := Parser.mkInputContext src input.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  if let some (imports, _) := loaded? then
    if importsOf header != imports then return false
  let setup? ← setupFile?.mapM ModuleSetup.load
  -- Elaborate proofs synchronously so every info tree is complete when we read it.
  let sync (opts : Options) : Options := opts.setBool `Elab.async false
  let (env, messages, opts) ← match setup? with
    | none =>
      let opts := sync Options.empty
      match loaded? with
      | some (_, env) => pure (env, messages, opts)
      | none =>
        let (env, messages) ← processHeader header opts messages inputCtx
        pure (env, messages, opts)
    | some setup =>
      setup.dynlibs.forM Lean.loadDynlib
      let header : HeaderSyntax := header
      let (env, messages) ← processHeaderCore header.startPos
        (setup.imports?.getD header.imports) (setup.isModule || header.isModule)
        (sync setup.options.toOptions) messages inputCtx (plugins := setup.plugins)
        (mainModule := setup.name) (package? := setup.package?) (arts := setup.importArts)
        (headerStx? := header)
      pure (env, messages, sync (← projectOptions setup))
  -- Lean does not carry these over into the final state: without them a failed import
  -- would leave only the errors that follow from it.
  let headerMessages := messages
  -- With an import that could not be loaded the file is read in an empty environment,
  -- and nothing Lean then says about it means anything. Say so, for the caller to stop.
  let importError? ← headerMessages.toList.findSomeM? fun m => do
    if m.severity matches .error then return some (← m.data.toString) else return none
  let cmdState : Command.State :=
    { Command.mkState env messages opts with infoState := { enabled := true } }
  let st ← IO.processCommands inputCtx parserState cmdState
  let fm := inputCtx.fileMap

  let finalEnv := st.commandState.env
  let mut cmds : Array Json := #[]
  let mut s : St := {}
  let mut idx := 0
  for t in st.commandState.infoState.trees do
    s := { s with known := { s.known with blocks := blocksIn t } }
    let (_, s') ← (walk fm idx none none none t).run s
    s := s'
    match topCommand? t with
    | some stx =>
      let (kind, name?) := declHeader stx
      let rests ← if (stx.find? (·.getKind == ``Lean.Parser.Command.example)).isSome  -- also `open X in example`
        then tryIO (exampleRests t) Json.null else pure Json.null
      let body? := declBody? stx
      cmds := cmds.push <| Json.mkObj [
        ("index", toJson idx), ("kind", toJson kind), ("name", toJson name?),
        ("pos", toJson (posJson fm stx)), ("rests", rests),
        ("body", toJson (body?.bind (posJson fm))),
        ("bodyKind", toJson (body?.map (·.getKind.toString)))]
    | none =>
      cmds := cmds.push <| Json.mkObj [
        ("index", toJson idx), ("kind", Json.null), ("name", Json.null), ("pos", Json.null)]
    idx := idx + 1

  let mut msgs : Array Json := #[]
  let mut seen : Array (Nat × Nat × String) := #[]
  for m in headerMessages.toList ++ st.commandState.messages.toList do
    let text ← m.data.toString
    if seen.contains (m.pos.line, m.pos.column, text) then
      continue
    seen := seen.push (m.pos.line, m.pos.column, text)
    let sev := match m.severity with
      | .error => "error"
      | .warning => "warning"
      | .information => "info"
    msgs := msgs.push <| Json.mkObj [
      ("severity", toJson sev), ("line", toJson m.pos.line), ("col", toJson m.pos.column),
      ("text", toJson text)]

  let decls ← tryIO (declsJson finalEnv) #[]
  let consts ← tryIO (constsJson finalEnv s.consts) (Json.mkObj [])

  let result := Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("file", toJson input.toString),
    ("lean", toJson Lean.versionString),
    ("importError", toJson importError?),
    ("messages", Json.arr msgs),
    ("commands", Json.arr cmds),
    ("decls", Json.arr decls),
    ("tactics", Json.arr s.nodes),
    ("indirect", toJson (s.indirect.map fun (id, found) => found.setObjVal! "tactic" (toJson id))),
    ("consts", consts)]
  IO.FS.writeFile output result.compress
  return true

/-- One line from standard input, without its end. -/
def readLine : IO String := do
  return (((← (← IO.getStdin).getLine).splitOn "\n").headD "").replace "\r" ""

/-- Load a library before there is a file to read. The first line of standard input is the
header to load; once that is done this prints `ready`, and the next two lines are the file and
where its trace goes. One file is read, in the environment `run` would have made for it. Lean
itself says here whether the file imports what was loaded; if not, nothing is written. -/
unsafe def wait : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let inputCtx := Parser.mkInputContext ((← readLine) ++ "\n") "<header>"
  let (header, _, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header (Options.empty.setBool `Elab.async false) messages inputCtx
  -- Anything Lean has to say about the imports belongs in the file's own trace.
  unless messages.toList.isEmpty do return 3
  let out ← IO.getStdout
  out.putStrLn "ready"
  out.flush
  let input ← readLine
  let output ← readLine
  if output.isEmpty then return 3  -- no file came
  return if ← run input output none (some (importsOf header, env)) then 0 else 3

end ProofLens

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--wait"] =>
    try ProofLens.wait
    catch e =>
      IO.eprintln s!"prooflens-extract: {e}"
      return 1
  | input :: output :: rest =>
    if rest.length > 1 then
      IO.eprintln "usage: prooflens-extract <input.lean> <output.json> [<setup.json>]"
      return 2
    try
      discard <| ProofLens.run input output (rest.head?.map System.FilePath.mk)
      return 0
    catch e =>
      IO.eprintln s!"prooflens-extract: {e}"
      return 1
  | _ =>
    IO.eprintln "usage: prooflens-extract <input.lean> <output.json> [<setup.json>]"
    return 2
