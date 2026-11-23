"""Checks the proof-tree builder against a real trace of examples/Basics.lean.

The fixture was produced by the extractor with Lean 4.36.0. If the extractor or
Lean changes, regenerate it:
    python -m prooflens extract examples/Basics.lean
    copy build\\Basics.trace.json tests\\fixtures\\Basics.trace.json
"""
import json
from pathlib import Path

from prooflens.explain import trace_text
from prooflens.model import Node, build_document

ROOT = Path(__file__).resolve().parent.parent


def load():
    trace = json.loads((ROOT / "tests/fixtures/Basics.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (ROOT / "examples/Basics.lean").read_text(encoding="utf-8"))


def outline(n, depth=0):
    mark = "*" if n.is_subproof else ""
    out = [f"{'  ' * depth}{n.kind}{mark} {n.head.splitlines()[0]}"]
    for c in n.children:
        out += outline(c, depth + 1)
    return out


def test_all_verified():
    doc = load()
    assert [t.name for t in doc.theorems] == [
        "zero_add'", "and_swap", "even_add_even", "le_add_right'", "length_append'"]
    assert all(t.status == "verified" for t in doc.theorems)


def test_bullets_and_punctuation_are_not_steps():
    thm = load().theorems[1]
    assert thm.statement == "theorem and_swap (p q : Prop) : p ∧ q → q ∧ p"
    assert outline(thm.root)[1:] == [
        "  step intro h", "  step constructor", "  step exact h.2", "  step exact h.1"]


def test_rw_rules_are_substeps_with_their_own_goals():
    thm = load().theorems[0]
    rw = thm.nodes()["t0.1.2"]
    assert rw.head == "rw [← Nat.add_assoc, ih]"
    assert [c.head.split("  --")[0] for c in rw.children] == ["← Nat.add_assoc", "ih", "rfl"]
    first = rw.children[0]
    assert first.focus()[0][0]["target"] == "0 + (k + 1) = k + 1"
    assert first.focus()[1][0]["target"] == "0 + k + 1 = k + 1"
    assert first.lemmas == ["Nat.add_assoc"]
    assert not rw.is_subproof  # a rewrite chain is one step, not a sub-argument


def test_multi_step_case_is_a_subproof():
    thm = load().theorems[4]
    assert [n.id for n in thm.subproofs()] == ["t4", "t4.1.2"]
    case = thm.nodes()["t4.1.2"]
    assert (case.kind, case.label, case.head) == ("case", "case cons", "| cons x xs ih =>")


def load_mathlib():
    trace = json.loads((ROOT / "tests/fixtures/MathlibBasics.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (ROOT / "examples/MathlibBasics.lean").read_text(encoding="utf-8"))


def by_name(doc, name):
    return next(t for t in doc.theorems if t.name == name)


def test_effect_says_which_way_a_step_works():
    nodes = by_name(load_mathlib(), "injective_comp'").nodes()
    assert nodes["t3.1"].effect() == (
        "introduces `x`, `y`; adds the known fact `hxy : (g ∘ f) x = (g ∘ f) y`; the claim becomes `x = y`")
    backward = nodes["t3.2"].effect()  # apply hf
    assert backward.startswith("replaces the claim `x = y` by `f x = f y`") and "backward step" in backward
    assert nodes["t3.4"].effect() == "finishes the proof of `g (f x) = g (f y)`"


def test_effect_of_forward_steps_splits_and_automation():
    doc = load_mathlib()
    amgm = by_name(doc, "two_mul_le_add_sq'").nodes()
    assert amgm["t0.1"].effect() == "adds the known fact `h : 0 ≤ (a - b) ^ 2`; the claim is unchanged"
    assert amgm["t0.3"].effect() == (  # rw [expand] at h
        "changes the known fact `h` from `0 ≤ (a - b) ^ 2` to `0 ≤ a ^ 2 - 2 * a * b + b ^ 2`; "
        "the claim is unchanged")
    assert amgm["t0.4"].automation and "Lean records no intermediate steps" in amgm["t0.4"].effect()
    cases = by_name(doc, "sq_nonneg_cases").nodes()["t6.1"].effect()
    assert cases.startswith("splits this into 2 goals")
    assert "case inl: adds the known fact `h : 0 ≤ x`" in cases and "case inr: adds the known fact `h : x < 0`" in cases
    even = by_name(doc, "even_sq_of_even").nodes()["t1.1"].effect()
    assert even == ("introduces `k`; adds the known fact `hk : n = k + k`; "
                    "`h : Even n` is no longer available; the claim is unchanged")


def goal(gid, target, *hyps, tag=None):
    return {"id": gid, "tag": tag, "target": target, "pretty": target,
            "hyps": [{"name": n, "type": t, "isProp": p} for n, t, p in hyps]}


def step(before, after, **kw):
    return Node(lean_kind="x", start=(1, 0), end=(1, 1), goals_before=before, goals_after=after, used=[], **kw)


def test_effect_claims_nothing_the_goals_do_not_show():
    a, b = goal("a", "P"), goal("b", "Q")
    # A step that leaves the goals alone has not finished anything.
    assert step([a, b], [a, b]).effect() == "neither closes a goal nor creates one"
    assert step([a, b], [b, a]).effect().startswith("reorders the pending goals")
    # A hypothesis that disappears may have been used or merely cleared: say only that it is gone.
    had = goal("a", "P", ("h", "A", True), ("x", "Nat", False))
    assert step([had], [goal("c", "P", ("x", "Nat", False))]).effect() == (
        "`h : A` is no longer available; the claim is unchanged")
    # A name Lean invented is shown the way Lean shows it, and a changed object is not called a fact.
    after = goal("c", "P", ("h", "A", True), ("x", "Int", False), ("a._@.M._hyg.7", "B", True))
    assert step([had], [after]).effect() == (
        "changes the type of `x` from `Nat` to `Int`; adds the known fact `a✝ : B`; the claim is unchanged")


def reading(node):
    return [(it["depth"], it["lean"], it["text"]) for it in node.exact()]


def own_steps(sub):
    """The steps a sub-proof's reading must cover: all inside it, down to (and
    including) any nested sub-proof, which has a reading of its own."""
    for c in sub.children:
        yield c.id
        if not c.is_subproof:
            yield from own_steps(c)


def test_exact_reading_is_assembled_from_the_effects():
    thm = load().theorems[1]  # and_swap
    assert reading(thm.root) == [
        (0, "", "Given `p q : Prop`. To prove: `p ∧ q → q ∧ p`."),
        (0, "intro h", "Adds the known fact `h : p ∧ q`; the claim becomes `q ∧ p`."),
        (0, "constructor", "Splits this into 2 goals, each to be proved separately: "
                           "(1) case left: replaces the claim `q ∧ p` by `q`; "
                           "(2) case right: replaces the claim `q ∧ p` by `p`."),
        (0, "exact h.2", "Case `left`: finishes the proof of `q`."),
        (0, "exact h.1", "Case `right`: finishes the proof of `p`."),
    ]
    # Every line cites a real step, and every step of the sub-proof is cited.
    for t in load().theorems + load_mathlib().theorems:
        for sub in t.subproofs():
            cited = {s for it in sub.exact() for s in it["steps"]}
            assert cited <= set(t.nodes())
            assert set(own_steps(sub)) <= cited
            for it in sub.exact():
                if it["lean"]:  # a step's line is its effect, word for word
                    node = t.nodes()[it["steps"][0]]
                    assert not node.effect() or node.effect().lower() in it["text"].lower()


def test_exact_reading_states_a_case_before_working_in_it():
    thm = load().theorems[0]  # zero_add': induction, with the cases nested inside it
    lines = reading(thm.root)
    assert lines[0] == (0, "", "Given `n : Nat`. To prove: `0 + n = n`.")
    assert (1, "rfl", "Case `zero`: finishes the proof of `0 + 0 = 0`.") in lines
    assert lines[1] == (0, "induction n with", "This block as a whole proves `0 + n = n`. The steps inside it:")
    at = lines.index((1, "", "Case `succ`. New here: `k : Nat`, `ih : 0 + k = k`. "
                             "No longer available: `n : Nat`. To prove: `0 + (k + 1) = k + 1`."))
    assert lines[at + 1][:2] == (1, "rw [← Nat.add_assoc, ih]")
    assert lines[at + 2][0] == 2 and lines[at + 2][2].startswith("Replaces the claim `0 + (k + 1) = k + 1`")


def test_exact_reading_of_nested_parts_and_calc_links():
    thm = load().theorems[4]  # length_append': the cons case is a sub-proof of its own
    assert reading(thm.root)[-1] == (
        1, "| cons x xs ih =>", "Case `cons`: this block as a whole proves "
        "`(x :: xs ++ ys).length = (x :: xs).length + ys.length` (its steps are set out separately below).")
    case = thm.nodes()["t4.1.2"]
    assert reading(case)[0][2].startswith("Case `cons`. Given `ys : List Nat`, `x : Nat`, `xs : List Nat`, `ih : ")
    assert len(reading(case)) == 3  # the goal, then its two steps

    calc = by_name(load_mathlib(), "abs_mul_le_one")
    lines = reading(calc.root)
    assert (1, "|x * y| = |x| * |y| := abs_mul x y",
            "One link of the calc chain, as the author wrote it; Lean records no goals for it.") in lines
    assert lines[-2] == (1, "_ = 1 :=", "One link of the calc chain, as the author wrote it. The steps inside it:")
    assert lines[-1] == (2, "norm_num", "Proves `1 * 1 = 1` outright; Lean records no intermediate steps for it.")
    assert reading(calc.nodes()["t4.1.2"])[0][2].endswith("To prove: `|x| * |y| ≤ 1 * 1`.")


def test_exact_reading_only_for_proofs_lean_accepted():
    root = load().theorems[1].root
    assert root.to_json()["exact"] and root.to_json(verified=False)["exact"] == []
    assert all(c["exact"] == [] for c in root.to_json()["children"])  # steps carry none of their own


def test_calc_chain_is_shown_link_by_link():
    thm = by_name(load_mathlib(), "abs_mul_le_one")
    calc = thm.nodes()["t4.1"]
    assert [c.head for c in calc.children] == [
        "|x * y| = |x| * |y| := abs_mul x y", "_ ≤ 1 * 1 :=", "_ = 1 :="]
    assert all(c.synthetic and c.effect() == "" for c in calc.children)
    assert calc.children[0].lemmas == ["abs_mul"]
    assert [n.head for n in calc.children[1].children] == [
        "apply mul_le_mul hx hy", "exact abs_nonneg y", "norm_num"]


def test_mathlib_plumbing_is_kept_out_of_lemma_lists():
    doc = load_mathlib()
    shown = {l for t in doc.theorems for n in t.root.walk() for l in n.lemmas}
    assert {"sq_nonneg", "abs_mul", "mul_le_mul", "abs_nonneg", "le_or_gt", "Finset.sum_range_succ"} <= shown
    assert not any("inst" in l or l.startswith(("Mathlib.", "Linarith.")) for l in shown)
    intro = by_name(doc, "injective_comp'").nodes()["t3.1"]
    assert intro.head == "intro x y hxy" and intro.is_leaf  # one step, not one per name


def test_trace_text_shows_lean_goals():
    doc = load()
    text = trace_text(doc.theorems[2], doc.consts)
    assert "⊢ ∃ k, a + b = 2 * k" in text
    assert "Nat.mul_add : " in text
