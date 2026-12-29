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
      ("target", toJson target), ("isProp", toJson isP),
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

abbrev M := StateT St IO

/-- Walk an info tree, recording every user-written tactic with its goals. -/
partial def walk (fm : FileMap) (cmd : Nat) (ctx? : Option ContextInfo) (parent : Option Nat) :
    InfoTree → M Unit
  | .context pc t => walk fm cmd (pc.mergeIntoOuter? ctx?) parent t
  | .hole _ => pure ()
  | .node info children => do
    let mut parent' := parent
    match info, ctx? with
    | .ofTacticInfo ti, some ctx =>
      if isOriginal ti.stx then
        if let some pos := posJson fm ti.stx then
          let before ← tryIO (goalsJson { ctx with mctx := ti.mctxBefore } ti.goalsBefore) #[]
          let after ← tryIO (goalsJson { ctx with mctx := ti.mctxAfter } ti.goalsAfter) #[]
          let used ← tryIO (usedConstants { ctx with mctx := ti.mctxAfter } ti.goalsBefore) #[]
          let id := (← get).nodes.size
          let node := Json.mkObj [
            ("id", toJson id), ("cmd", toJson cmd), ("parent", toJson parent),
            ("kind", toJson ti.stx.getKind.toString), ("pos", pos),
            ("goalsBefore", Json.arr before), ("goalsAfter", Json.arr after),
            ("used", toJson (used.map (·.toString)))]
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
      walk fm cmd ctx' parent' c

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
    let (_, s') ← (walk fm idx none none t).run s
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
