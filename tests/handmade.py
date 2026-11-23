"""Small proofs written out by hand as the extractor would report them, for cases the
fixture files do not contain."""
from prooflens.model import build_document


def goal(gid, target, *hyps, tag=None):
    return {"id": gid, "tag": tag, "target": target, "pretty": target,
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


def _document(source: str, proof: str, tactics: list[tuple]) -> object:
    """`tactics`: (parent index or None, kind, text in the source, goals before, goals after)."""
    trace = {"file": "T.lean", "lean": "4", "messages": [], "decls": [], "consts": {}, "tactics": [
        {"id": i, "cmd": 0, "parent": parent, "kind": kind, "pos": _span(source, text),
         "goalsBefore": list(before), "goalsAfter": list(after), "used": []}
        for i, (parent, kind, text, before, after) in enumerate(tactics)
    ], "commands": [{"index": 0, "kind": "Lean.Parser.Command.theorem", "name": "t",
                     "pos": _span(source, source.rstrip()), "body": _span(source, proof),
                     "bodyKind": "Lean.Parser.Term.byTactic"}]}
    return build_document(trace, source)


def induction_doc(on: str = "h"):
    """`induction h with ...` on the known fact `h : n < m`, or with on="n" on the variable."""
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


def limit_doc():
    """A proof that a sequence tends to infinity, with a fact about convergence to 0 at hand."""
    source = ("theorem t (r : ℝ) (h : Tendsto (fun n => r ^ n) atTop (𝓝 0)) :\n"
              "    Tendsto (fun n => |r| ^ n) atTop atTop := by\n  exact foo h\n")
    proof = source[source.index("by\n"):].rstrip()
    start = goal("g0", "Tendsto (fun n => |r| ^ n) atTop atTop", ("r", "ℝ", False),
                 ("h", "Tendsto (fun n => r ^ n) atTop (𝓝 0)", True))
    return _document(source, proof, [
        (None, "Lean.Parser.Term.byTactic", proof, [start], []),
        (0, "Lean.Parser.Tactic.exact", "exact foo h", [start], []),
    ])
