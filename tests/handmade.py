"""Small proofs written out by hand as the extractor would report them, for cases the
fixture files do not contain."""
from prooflens.model import build_document


def goal(gid, target, *hyps, tag=None, traps=()):
    return {"id": gid, "tag": tag, "target": target, "pretty": target, "traps": list(traps),
            "hyps": [{"name": n, "type": t, "isProp": p} for n, t, p in hyps]}


def _span(source: str, text: str) -> dict:
    """Where `text` stands in `source`, as the extractor gives positions."""
    start = source.index(text)
    end = start + len(text)

    def at(offset):
        before = source[:offset]
        return before.count("\n") + 1, offset - (before.rfind("\n") + 1)

    (l1, c1), (l2, c2) = at(start), at(end)
    return {"line": l1, "col": c1, "endLine": l2, "endCol": c2}


def _document(source: str, proof: str, tactics: list[tuple], command: dict | None = None,
              used: tuple = ()) -> object:
    """`tactics`: (parent index or None, kind, text in the source, goals before, goals after).
    `command`: what the extractor reports differently for this declaration, if anything.
    `used`: the constants Lean saw in the last step."""
    trace = {"file": "T.lean", "lean": "4", "messages": [], "decls": [], "consts": {}, "tactics": [
        {"id": i, "cmd": 0, "parent": parent, "kind": kind, "pos": _span(source, text),
         "goalsBefore": list(before), "goalsAfter": list(after), "used": [],
         "synthetic": kind in ("Lean.calcFirstStep", "Lean.calcStep")}  # the links of a chain, which have no goals of their own
        for i, (parent, kind, text, before, after) in enumerate(tactics)
    ], "commands": [{"index": 0, "kind": "Lean.Parser.Command.theorem", "name": "t",
                     "pos": _span(source, source.rstrip()), "body": _span(source, proof),
                     "bodyKind": "Lean.Parser.Term.byTactic", **(command or {})}]}
    trace["tactics"][-1]["used"] = list(used)
    return build_document(trace, source)


def induction_doc(on: str = "h"):
    """`induction h with ...` on the known fact `h : n < m`, or with on="n" on the variable, or by a
    rule of its own with on="h using Nat.lt_induction"."""
    source = (f"theorem t (n m : Nat) (h : n < m) : n ! < m ! := by\n"
              f"  induction {on} with\n  | refl => simp\n  | step hk ih => omega\n")
    proof = source[source.index("by\n"):].rstrip()
    block = proof[proof.index("induction"):]
    context = [("n", "Nat", False), ("m", "Nat", False), ("h", "n < m", True)]
    start = goal("g0", "n ! < m !", *context)
    refl = goal("g1", "n ! < n.succ !", ("n", "Nat", False), tag="refl")
    step = goal("g2", "n ! < k.succ !", ("n", "Nat", False), ("k", "Nat", False),
                ("hk", "n.succ.le k", True), ("ih", "n ! < k !", True), tag="step")
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.induction", block, [start], []),
        (1, "Lean.Parser.Tactic.simp", "simp", [refl], []),
        (1, "Lean.Parser.Tactic.omega", "omega", [step], []),
    ])


def runs_doc(does: str):
    """`rw [h]` run several times: "x" on a goal of its own, and "-" without any change, as `repeat` ends."""
    source = "theorem t (h : a = b) : p := by\n  repeat rw [h]\n"
    proof = source[source.index("by\n"):].rstrip()
    h = ("h", "a = b", True)
    start, runs = goal("g0", "p", h), []
    for i, what in enumerate(does):
        before = goal(f"g{i}.0", f"q {i} a", h)
        runs.append((0, "Lean.Parser.Tactic.rwSeq", "rw [h]", [before], [goal(f"g{i}.1", f"q {i} b", h) if what == "x" else before]))
    return _document(source, proof, [(None, "Lean.Parser.Term.byTactic", proof, [start], []), *runs])


def limit_doc():
    """A proof that a sequence tends to infinity, with a fact about convergence to 0 at hand."""
    source = ("theorem t (r : ℝ) (h : Tendsto (fun n => r ^ n) atTop (𝓝 0)) :\n"
              "    Tendsto (fun n => |r| ^ n) atTop atTop := by\n  exact grows r\n")
    proof = source[source.index("by\n"):].rstrip()
    start = goal("g0", "Tendsto (fun n => |r| ^ n) atTop atTop", ("r", "ℝ", False),
                 ("h", "Tendsto (fun n => r ^ n) atTop (𝓝 0)", True))
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.exact", "exact grows r", [start], []),
    ])


def iff_doc():
    """`refine ⟨proof of one direction, fun h => ?_⟩` on an equivalence."""
    source = ("theorem t (n m : Nat) : n ! < m ! ↔ n < m := by\n"
              "  refine ⟨fun h => lt_of_fact h, fun h => ?_⟩\n  exact fact_lt h\n")
    proof = source[source.index("by\n"):].rstrip()
    context = [("n", "Nat", False), ("m", "Nat", False)]
    start = goal("g0", "n ! < m ! ↔ n < m", *context)
    left = goal("g1", "n ! < m !", *context, ("h", "n < m", True))
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.refine", "refine ⟨fun h => lt_of_fact h, fun h => ?_⟩", [start], [left]),
        (0, "Lean.Parser.Tactic.exact", "exact fact_lt h", [left], []),
    ])


def rounding_doc():
    """Natural-number division and square root, which Lean prints like the ordinary kind."""
    source = ("theorem t (n : Nat) (h : n / 3 < n.sqrt) : 3 * (n / 3) ≤ n := by\n"
              "  have hs : n.sqrt ≤ n := Nat.sqrt_le_self n\n  omega\n")
    proof = source[source.index("by\n"):].rstrip()
    hyps = [{"name": "n", "type": "Nat", "isProp": False},
            {"name": "h", "type": "n / 3 < n.sqrt", "isProp": True, "traps": ["natDiv", "natSqrt"]}]
    known = {"name": "hs", "type": "n.sqrt ≤ n", "isProp": True, "traps": ["natSqrt"]}
    start = {"id": "g0", "tag": None, "target": "3 * (n / 3) ≤ n", "pretty": "", "traps": ["natDiv"], "hyps": hyps}
    after = dict(start, id="g1", hyps=hyps + [known])
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.tacticHave_", "have hs : n.sqrt ≤ n := Nat.sqrt_le_self n", [start], [after]),
        (0, "Lean.Parser.Tactic.omega", "omega", [after], []),
    ])


def recursive_doc():
    """A step that uses the theorem being proved (here called `t`) on a smaller value."""
    source = "theorem t (k : Nat) : P (k + 1) := by\n  exact step_up (t k)\n"
    proof = source[source.index("by\n"):].rstrip()
    start = goal("g0", "P (k + 1)", ("k", "Nat", False))
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.exact", "exact step_up (t k)", [start], []),
    ])


def stale_fact_doc():
    """A fact that is rewritten and then used: `hnm` no longer says what it said at first."""
    source = ("theorem t (n m : Nat) (h : n ! = m !) (hnm : n ! < m !) : n = m := by\n"
              "  rw [h] at hnm\n  cases lt_irrefl _ hnm\n")
    proof = source[source.index("by\n"):].rstrip()
    context = [("n", "Nat", False), ("m", "Nat", False), ("h", "n ! = m !", True)]
    start = goal("g0", "n = m", *context, ("hnm", "n ! < m !", True))
    after = goal("g1", "n = m", *context, ("hnm", "m ! < m !", True))
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.rwSeq", "rw [h] at hnm", [start], [after]),
        (0, "Lean.Parser.Tactic.cases", "cases lt_irrefl _ hnm", [after], []),
    ])


def cosine_doc(also_of_a_power: bool = False):
    """Lean's `cos x ^ 2`, which is (cos x)²; optionally with a fact about cos (x ^ 2) at hand."""
    given = " (h : cos (x ^ 2) = 0)" if also_of_a_power else ""
    source = f"theorem t (x : ℝ){given} : cos x ^ 2 = 1 / 2 + cos (2 * x) / 2 := by\n  rw [cos_sq]\n"
    proof = source[source.index("by\n"):].rstrip()
    context = [("x", "ℝ", False)] + ([("h", "cos (x ^ 2) = 0", True)] if also_of_a_power else [])
    start = goal("g0", "cos x ^ 2 = 1 / 2 + cos (2 * x) / 2", *context)
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.rwSeq", "rw [cos_sq]", [start], []),
    ])


def mathlib_lemma_doc(as_term: bool = False):
    """Mathlib's `lemma` keyword, for which the extractor reports neither name nor body:
    proved by one `by` block, or (as_term) by a term with a `by` block inside it."""
    body = "le_of_eq (by simp)" if as_term else "by\n  simp"
    source = f"lemma t (n : Nat) : n + 0 ≤ n := {body}\n"
    block = source[source.index("by"):].rstrip().rstrip(")")
    start = goal("g0", "n + 0 = n" if as_term else "n + 0 ≤ n", ("n", "Nat", False))
    return _document(source, block, [
        (None, "Lean.Parser.Term.byTactic", block, [start], []),
        (0, "Lean.Parser.Tactic.simp", "simp", [start], []),
    ], command={"kind": "lemma", "name": None, "body": None, "bodyKind": None})


def restated_hypothesis_doc():
    """Inside a case that brings in `ih`, a step restates `ih`: Lean gives it a new identity
    and another statement, but it is the hypothesis already there."""
    source = ("theorem t (n : Nat) : P n := by\n  induction n with\n  | zero => simp\n"
              "  | succ k ih =>\n    dsimp [P] at *\n    omega\n")
    proof = source[source.index("by\n"):].rstrip()
    block = proof[proof.index("induction"):]
    case = block[block.index("| succ"):]
    start = goal("g0", "P n", ("n", "Nat", False))
    zero = goal("g1", "P 0", tag="zero")

    def succ(gid, fvar, known, claim):
        made = goal(gid, claim, ("k", "Nat", False), ("ih", known, True), tag="succ")
        made["hyps"][1]["fvar"] = fvar
        return made

    folded, unfolded = succ("g2", "f1", "P k", "P (k + 1)"), succ("g3", "f2", "0 ≤ k", "0 ≤ k + 1")
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.induction", block, [start], []),
        (1, "Lean.Parser.Tactic.simp", "simp", [zero], []),
        (1, "Lean.Parser.Tactic.inductionAlt", case, [folded], []),
        (3, "Lean.Parser.Tactic.dsimp", "dsimp [P] at *", [folded], [unfolded]),
        (3, "Lean.Parser.Tactic.omega", "omega", [unfolded], []),
    ])


def embedding_doc():
    """A count of injective maps, with a long number: `↪` is not `→`, and every digit counts."""
    source = "theorem t : ‖Fin 23 ↪ Fin 365‖ = 42200819302092359872395663 := by\n  decide\n"
    proof = source[source.index("by\n"):].rstrip()
    start = goal("g0", "‖Fin 23 ↪ Fin 365‖ = 42200819302092359872395663")
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.decide", "decide", [start], []),
    ])


def composition_doc():
    """A square of maps in a category, with a condition on the category: a step that needs it."""
    source = "theorem t [HasPushouts C] (h : f ≫ g = u ≫ v) : f ≫ g ≫ w = u ≫ v ≫ w := by\n  simp [reassoc_of% h]\n"
    proof = source[source.index("by\n"):].rstrip()
    start = goal("g0", "f ≫ g ≫ w = u ≫ v ≫ w", ("C", "Type u", False), ("inst✝¹", "Category.{v, u} C", False),
                 ("inst✝", "HasPushouts C", True), ("f", "X ⟶ Y", False), ("g", "Y ⟶ Z", False), ("u", "X ⟶ W", False),
                 ("v", "W ⟶ Z", False), ("w", "Z ⟶ T", False), ("h", "f ≫ g = u ≫ v", True))
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.simp", "simp [reassoc_of% h]", [start], []),
    ])


def primed_dagger_doc():
    """An author's own σ' that Lean has marked, beside a marked σ."""
    source = "theorem t : P := by\n  simp\n"
    proof = source[source.index("by\n"):].rstrip()
    start = goal("g0", "add σ✝ σ'✝ = σ'✝", ("σ✝", "S", False), ("σ'✝", "S", False))
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.simp", "simp", [start], []),
    ])


def denied_iff_doc():
    """`¬p ↔ ¬q` by `Iff.not`: one direction stays open, the other is proved inside the step. What is assumed in the one is what
    the other one ends in."""
    source = ("theorem t (p q : Prop) (hq : p → q) (hp : q → p) : ¬p ↔ ¬q := by\n"
              "  refine Iff.not ⟨fun h ↦ ?_, fun h ↦ by exact hp h⟩\n  exact hq h\n")
    context = [("p", "Prop", False), ("q", "Prop", False), ("hq", "p → q", True), ("hp", "q → p", True)]
    start, there = goal("g0", "¬p ↔ ¬q", *context), goal("g1", "q", *context, ("h", "p", True), tag="refine_1")
    back = goal("g2", "p", *context, ("h", "q", True))
    return _document(source, source[source.index("by\n"):].rstrip(), [
        (None, "Lean.Parser.Term.byTactic", source[source.index("by\n"):].rstrip(), [start], []),
        (0, "Lean.Parser.Tactic.refine", "refine Iff.not ⟨fun h ↦ ?_, fun h ↦ by exact hp h⟩", [start], [there]),
        (1, "Lean.Parser.Term.byTactic", "by exact hp h", [back], []),
        (2, "Lean.Parser.Tactic.exact", "exact hp h", [back], []),
        (0, "Lean.Parser.Tactic.exact", "exact hq h", [there], []),
    ])
