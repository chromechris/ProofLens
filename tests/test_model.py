"""Checks the proof-tree builder against a real trace of examples/Basics.lean.

The fixture was produced by the extractor with Lean 4.36.0. If the extractor or
Lean changes, regenerate it:
    python -m prooflens extract examples/Basics.lean
    copy build\\Basics.trace.json tests\\fixtures\\Basics.trace.json
"""
import json
from pathlib import Path

import pytest

from prooflens.explain import sheet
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
        "introduces `x y : α`; adds the known fact `hxy : (g ∘ f) x = (g ∘ f) y`; the claim becomes `x = y`")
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
    assert even == ("introduces `k : ℤ`; adds the known fact `hk : n = k + k`; "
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
        (0, "exact h.2", "Case `left`: finishes the proof of `q`; the step names the known fact `h : p ∧ q`."),
        (0, "exact h.1", "Case `right`: finishes the proof of `p`; the step names the known fact `h : p ∧ q`."),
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
    # A link written `_ = 1` does not say what it relates; the goal of its block does.
    assert lines[-2] == (1, "_ = 1 :=", "One link of the calc chain, as the author wrote it; the steps "
                                        "written for it prove `1 * 1 = 1`. The steps inside it:")
    assert lines[-1] == (2, "norm_num", "Proves `1 * 1 = 1` outright; Lean records no intermediate steps for it.")
    assert reading(calc.nodes()["t4.1.2"])[0][2].endswith("To prove: `|x| * |y| ≤ 1 * 1`.")
    assert "the steps written for it prove `|x| * |y| ≤ 1 * 1` (its steps" in lines[-3][2]
    # Where the block is only an argument of the justification, its goal is a side
    # condition, not the link, and nothing is claimed.
    link = calc.nodes()["t4.1.3"]
    assert link.link_goal()["target"] == "1 * 1 = 1"
    link.text = link.text.replace(":= by", ":= congrArg id (by") + ")"
    assert link.link_goal() is None


def span(l1, c1, l2, c2):
    return {"line": l1, "col": c1, "endLine": l2, "endCol": c2}


def tactic(tid, parent, kind, pos, before, after=()):
    return {"id": tid, "cmd": 0, "parent": parent, "kind": kind, "pos": pos,
            "goalsBefore": list(before), "goalsAfter": list(after), "used": []}


def pair_trace(**body):
    """`theorem t ... := ⟨by simp, by omega⟩`: a term with two tactic blocks in it."""
    left = goal("g1", "n + 0 = n", ("n", "Nat", False))
    right = goal("g2", "0 + n = n", ("n", "Nat", False))
    by = "Lean.Parser.Term.byTactic"
    return {"file": "T.lean", "lean": "4", "messages": [], "decls": [], "consts": {}, "tactics": [
        tactic(0, None, by, span(2, 3, 2, 10), [left]),
        tactic(1, 0, "Lean.Parser.Tactic.simp", span(2, 6, 2, 10), [left]),
        tactic(2, None, by, span(2, 12, 2, 20), [right]),
        tactic(3, 2, "Lean.Parser.Tactic.omega", span(2, 15, 2, 20), [right]),
    ], "commands": [{"index": 0, "kind": "Lean.Parser.Command.theorem", "name": "t",
                     "pos": span(1, 0, 2, 21), **body}]}


PAIR = "theorem t (n : Nat) : n + 0 = n ∧ 0 + n = n :=\n  ⟨by simp, by omega⟩\n"


def test_term_with_tactic_blocks_is_not_read_as_a_tactic_proof():
    trace = pair_trace(body=span(2, 2, 2, 21), bodyKind="Lean.Parser.Term.anonymousCtor")
    (thm,) = build_document(trace, PAIR).theorems
    assert thm.pieces and thm.status == "verified"
    assert thm.statement == "theorem t (n : Nat) : n + 0 = n ∧ 0 + n = n"
    lines = reading(thm.root)
    # No "To prove" for the whole proof: neither block's goal is the theorem.
    assert lines[0][2].startswith("This proof is written as a term") and "not the whole argument" in lines[0][2]
    assert lines[1:] == [
        (0, "", "Given `n : Nat`. To prove: `n + 0 = n`."),
        (0, "simp", "Proves `n + 0 = n` outright; Lean records no intermediate steps for it."),
        (0, "", "Given `n : Nat`. To prove: `0 + n = n`."),
        (0, "omega", "Proves `0 + n = n` outright; Lean records no intermediate steps for it."),
    ]
    assert "not the whole argument" in sheet(thm, thm.root, {}).text  # the model is told the same


def test_one_by_block_is_a_tactic_proof_and_old_traces_are_read_as_before():
    whole = pair_trace(body=span(2, 3, 2, 10), bodyKind="Lean.Parser.Term.byTactic")
    whole["tactics"] = whole["tactics"][:2]
    (thm,) = build_document(whole, PAIR).theorems
    assert not thm.pieces and reading(thm.root)[0] == (0, "", "Given `n : Nat`. To prove: `n + 0 = n`.")
    (old,) = build_document(pair_trace(), PAIR).theorems  # a trace without body positions
    assert not old.pieces


def load_imo():
    """Three proofs from Mathlib's Archive (IMO 1964 Q1), written by someone else and
    full of things the samples lack: a term proof, calc blocks, `<;>`, a `have` proved
    by a calc term. Regenerate with `python tools/realworld.py Imo1964Q1`."""
    trace = json.loads((ROOT / "tests/fixtures/Imo1964Q1.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (ROOT / "tests/fixtures/Imo1964Q1.lean").read_text(encoding="utf-8"))


def texts(node, base=None):
    return [it["text"] for it in node.exact(base)]


def test_real_term_proof_is_marked_and_its_statement_stops_at_the_proof():
    thm = by_name(load_imo(), "Imo1964Q1.two_pow_mod_seven")
    assert thm.pieces
    assert thm.statement == "theorem two_pow_mod_seven (n : ℕ) : 2 ^ n ≡ 2 ^ (n % 3) [MOD 7]"
    lines = texts(thm.root)
    assert lines[0].startswith("This proof is written as a term")
    # Each block is introduced with its own goal; none is offered as the theorem's.
    rounds_down = " Notation: A `/` between natural numbers, here and below, rounds down (`7 / 2 = 3`)."
    assert lines[1] == "Given `n : ℕ`, `t : ℕ := n % 3`. To prove: `2 ^ n = 2 ^ (3 * (n / 3) + t)`." + rounds_down
    assert sum(rounds_down in line for line in lines) == 1  # said once in a part, not on every line
    assert not any("To prove: `2 ^ n ≡ 2 ^ (n % 3) [MOD 7]`" in line for line in lines)
    assert not by_name(load_imo(), "imo1964_q1a").pieces


def test_calc_block_opens_with_its_own_goal_not_its_first_links():
    thm = by_name(load_imo(), "imo1964_q1a")
    base = thm.root.opening_goal()
    calc = next(n for n in thm.subproofs() if n.head.startswith("calc"))
    assert texts(calc, base)[0] == (
        "Besides what the proof started with: `t : ℕ := n % 3`, `this : t < 3`. "
        "To prove: `7 ∣ 2 ^ n - 1 ↔ 3 ∣ n`. Notation: A `-` between natural numbers, here and below, "
        "stops at 0 (`2 - 5 = 0`).")
    assert texts(thm.root)[1] == "Introduces `t : ℕ := n % 3`; the claim is unchanged."
    # A block written inside a step's own expression does not cut the step short.
    assert [it["lean"] for it in thm.root.exact()][2] == "have : t < 3 := Nat.mod_lt _ (by decide)"


def test_steps_inside_a_have_are_not_passed_off_as_proving_all_of_it():
    thm = by_name(load_imo(), "imo1964_q1b")
    have = next(n for n in thm.subproofs() if n.head.startswith("have H"))
    lines = texts(have, thm.root.opening_goal())
    # `have H : 2 ^ t + 1 ≡ 0 [MOD 7] := calc ...`: the tactic block proves only the first link.
    assert lines[0].startswith("This step as a whole adds the known fact `H : 2 ^ t + 1 ≡ 0 [MOD 7]`")
    assert lines[1].endswith("To prove: `2 ^ t + 1 ≡ 2 ^ n + 1 [MOD 7]`.")


def test_tactic_run_on_several_goals_is_described_run_by_run():
    thm = by_name(load_imo(), "imo1964_q1b")
    last = next(n for n in thm.root.walk() if n.head == "contradiction")
    assert len(last.runs) == 3
    assert last.effect() == ("is run 3 times, on different goals: run 1 (case «0»): finishes the proof of `False`; "
                             "run 2 (case «1»): finishes the proof of `False`; "
                             "run 3 (case «2»): finishes the proof of `False`")


def test_shadowed_hypothesis_is_not_mistaken_for_the_one_that_replaced_it():
    before = goal("a", "P", ("h", "A", True))
    after = goal("b", "P", ("h", "B", True), ("h", "C", True))  # Lean shows these as h✝ and h
    from prooflens.model import _as_lean_shows
    _as_lean_shows(after)
    assert step([before], [after]).effect() == (
        "changes the known fact `h` from `A` to `C`; adds the known fact `h✝ : B`; the claim is unchanged")


def test_reused_name_is_told_apart_by_leans_own_identity():
    from prooflens.model import _as_lean_shows

    def hyp(name, typ, prop, fvar):
        return {"name": name, "type": typ, "isProp": prop, "fvar": fvar}

    # An induction case `| cons b t hbt ih`: a new `t`, while the old one lives on as `t✝`.
    before = {"id": "a", "tag": None, "target": "P t", "pretty": "",
              "hyps": [hyp("t", "Finset I", False, "f1"), hyp("h", "Q t", True, "f2")]}
    after = {"id": "b", "tag": None, "target": "P (cons b t)", "pretty": "",
             "hyps": [hyp("t", "Finset I", False, "f1"), hyp("b", "I", False, "f3"),
                      hyp("t", "Finset I", False, "f4"), hyp("h", "Q (cons b t)", True, "f5")]}
    _as_lean_shows(after)
    assert [h["name"] for h in after["hyps"]] == ["t✝", "b", "t", "h"]
    assert step([before], [after]).effect() == (
        "changes the known fact `h` from `Q t✝` to `Q (cons b t)`; introduces `b : I`, `t : Finset I`; "
        "the earlier `t` is now shown as `t✝`; the claim becomes `P (cons b t)`")


def test_names_lean_made_up_are_numbered_the_way_lean_prints_them():
    from prooflens.model import _as_lean_shows
    g = goal("a", "P", ("inst._@.M._hyg.1", "Field K", False), ("inst._@.M._hyg.2", "Order K", False),
             ("r", "K", False), ("inst._@.M._hyg.3", "Top K", False))
    _as_lean_shows(g)
    assert [h["name"] for h in g["hyps"]] == ["inst✝²", "inst✝¹", "r", "inst✝"]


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


def test_sheet_gives_the_statements_of_the_lemmas_a_part_names():
    doc = load()
    text = sheet(doc.theorems[2], doc.theorems[2].root, doc.consts).text  # even_add_even
    assert "To prove: `∃ k, a + b = 2 * k`." in text
    assert "Nat.mul_add : " in text


def test_induction_on_a_known_fact_is_not_left_to_be_read_as_induction_on_a_variable():
    from handmade import induction_doc

    (thm,) = induction_doc().theorems
    line = reading(thm.root)[1]
    assert line[1] == "induction h with …"
    assert line[2] == ("This block as a whole proves `n ! < m !`; the induction is over the known fact "
                       "`h : n < m` itself (over the ways Lean's definition lets that fact hold), not "
                       "over a variable. The steps inside it:")
    # An induction on a variable needs no such note.
    (plain,) = induction_doc(on="n").theorems
    assert reading(plain.root)[1][2] == "This block as a whole proves `n ! < m !`. The steps inside it:"


def test_an_induction_by_a_rule_of_its_own_does_not_go_over_the_cases_of_a_definition():
    from handmade import induction_doc

    # The cases of `using` are those of the theorem named: `h : n < m` is not said to hold in the ways its definition lets it.
    (thm,) = induction_doc(on="h using Nat.lt_induction").theorems
    line = reading(thm.root)[1]
    assert line[1] == "induction h using Nat.lt_induction with …"
    assert line[2] == ("This block as a whole proves `n ! < m !`; the induction is over the known fact `h : n < m` itself "
                       "(by the cases of the rule `Nat.lt_induction`), not over a variable. The steps inside it:")


@pytest.mark.parametrize("does, end", [
    ("xxxxx", "by `q 3 b`; the other run is not listed here"),
    ("xxxx-", "; the other run changes nothing"),  # `repeat` tries once more, in vain: no fifth goal is changed
    ("xxxx--", "; the other 2 runs change nothing"),
    ("xxxxxx-", "; the other 3 runs, 1 of which changes nothing, are not listed here"),
    ("xxxx-x-", "; the other 3 runs, 2 of which change nothing, are not listed here"),
])
def test_a_run_that_changes_nothing_is_not_told_as_one_more_goal_that_is_changed(does, end):
    from handmade import runs_doc

    (thm,) = runs_doc(does).theorems
    step = next(n for n in thm.root.walk() if n.text == "rw [h]")
    assert step.effect().startswith(f"is run {len(does)} times, on different goals: run 1: ") and step.effect().endswith(end)


def test_limit_formulas_come_with_what_they_mean():
    from handmade import limit_doc
    from prooflens.model import _limit_notes

    to_infinity = ("`Tendsto f atTop atTop` means that `f` tends to infinity (it eventually stays above "
                   "every bound; this is not convergence to a number) as its argument tends to infinity.")
    to_zero = "`Tendsto f atTop (𝓝 0)` means that `f` converges to `0` as its argument tends to infinity."
    (thm,) = limit_doc().theorems
    goal_line, step_line = (text for _, _, text in reading(thm.root))
    assert goal_line.endswith(f" Notation: {to_zero} {to_infinity}")
    assert step_line == f"Finishes the proof of `Tendsto (fun n => |r| ^ n) atTop atTop`. Notation: {to_infinity}"
    # The filters are read off the formula itself, whatever brackets surround it.
    assert _limit_notes("`¬(Tendsto (abs ∘ fun n => r ^ n) atTop (𝓝 (0 + 1)))`") == (
        " Notation: `Tendsto f atTop (𝓝 (0 + 1))` means that `f` converges to `(0 + 1)` as its "
        "argument tends to infinity.")
    below = _limit_notes("`Tendsto f (𝓝 a) atBot`")
    assert "`f` tends to minus infinity (" in below and below.endswith(") as its argument tends to `a`.")
    # A filter this does not know is not guessed at, and prose about limits is left alone.
    assert _limit_notes("`Tendsto f (𝓝[>] 0) atTop`") == ""
    assert _limit_notes("`Tendsto f`, and Tendsto f atTop atTop outside code") == ""


def test_side_condition_of_a_rewrite_is_not_told_as_what_the_claim_became():
    thm = by_name(load_imo(), "imo1964_q1a")
    part = next(n for n in thm.subproofs() if n.head.startswith("7 ∣ 2 ^ n - 1 ↔ 2 ^ n ≡ 1"))
    lines = {lean: text for _, lean, text in reading(part)}
    # The rewrite as a whole closes the claim (its last rule leaves `x ↔ x`) and one condition stays open.
    assert lines["rw [Nat.ModEq.comm, Nat.modEq_iff_dvd']"].startswith(
        "Finishes the proof of `7 ∣ 2 ^ n - 1 ↔ 2 ^ n ≡ 1 [MOD 7]`, except that a side condition of the "
        "rewrite remains to be proved: `1 ≤ 2 ^ n`.")
    rule = lines["Nat.modEq_iff_dvd'"]
    assert "by `7 ∣ 2 ^ n - 1 ↔ 7 ∣ 2 ^ n - 1` (a backward step" in rule
    assert rule.endswith("; a side condition of the rewrite remains to be proved: `1 ≤ 2 ^ n`.")
    assert lines["apply Nat.one_le_pow'"] == "Finishes the proof of `1 ≤ 2 ^ n`."
    # A rule without hypotheses reads as before.
    assert "side condition" not in lines["Nat.ModEq.comm"]


def test_step_that_proves_one_direction_of_an_equivalence_says_so():
    from handmade import iff_doc
    from prooflens.model import _iff_sides

    (thm,) = iff_doc().theorems
    assert reading(thm.root)[1][2] == (
        "Adds the known fact `h : n < m`; the claim becomes `n ! < m !`; of the equivalence this leaves "
        "the direction from `n < m` to `n ! < m !`; the other direction, from `n ! < m !` to `n < m`, "
        "is proved by this step itself.")
    assert _iff_sides("(∃ k, p k) ↔ ∃ k, q k ↔ r") == ("∃ k, p k", "∃ k, q k ↔ r")
    # Not an equivalence as a whole: under a binder, a chain, inside brackets.
    for claim in ("∀ x, p x ↔ q x", "a ↔ b ↔ c", "¬(a ↔ b)", "fun x => a ↔ b", "a = b"):
        assert _iff_sides(claim) is None


def test_arithmetic_that_only_looks_ordinary_is_pointed_out_once_in_a_part():
    from handmade import rounding_doc

    (thm,) = rounding_doc().theorems
    goal_line, have_line, last = (text for _, _, text in reading(thm.root))
    # The goal line quotes `h : n / 3 < n.sqrt` and the claim: both kinds, each said once.
    assert goal_line.endswith(
        "To prove: `3 * (n / 3) ≤ n`. Notation: A `/` between natural numbers, here and below, rounds down "
        "(`7 / 2 = 3`). `k.sqrt`, here and below, is the natural-number square root of `k`: the largest "
        "natural number whose square is at most `k`. It is not the real root `√k`.")
    assert have_line == "Adds the known fact `hs : n.sqrt ≤ n`; the claim is unchanged."
    assert "Notation" not in last
    # A trace from before the extractor recorded this says nothing about it.
    old = load().theorems[0]
    assert not any("Notation" in text for _, _, text in reading(old.root))


def test_step_that_uses_the_theorem_itself_is_said_to():
    from handmade import induction_doc, recursive_doc

    (thm,) = recursive_doc().theorems
    assert reading(thm.root)[1][2] == (
        "Finishes the proof of `P (k + 1)`; `t` here is the theorem being proved itself, used on other "
        "values (a recursive use).")
    # A step that does not name the theorem says nothing of the kind.
    (other,) = induction_doc().theorems
    assert not any("recursive" in text for _, _, text in reading(other.root))


def test_what_only_looks_like_the_theorem_itself_is_not_called_a_recursive_use():
    from handmade import _document, goal

    def used(name, step, kind, lean_saw=(), part=""):
        source = f"theorem {name} (k : Nat) : P (k + 1) := by\n  {step}\n"
        proof = source[source.index("by\n"):].rstrip()
        start = goal("g0", "P (k + 1)", ("k", "Nat", False))
        (thm,) = _document(source, proof, [(None, "Lean.Parser.Term.byTactic", proof, [start], []),
                                           (0, kind, step, [start], []),
                                           *([(1, "ProofLens.part", part, [start], [])] if part else [])],
                           {"name": name}, lean_saw).theorems
        return list(thm.root.walk())[-1].own_use

    # The tactic `ext` in the proof of a theorem called `....ext`; the same word as a term is the theorem.
    assert used("SemilatticeSup.ext", "ext", "Lean.Elab.Tactic.Ext.ext") == ""
    assert used("SemilatticeSup.ext", "constructor <;> ext x", "Lean.Parser.Tactic.tacSeq") == ""
    assert used("SemilatticeSup.ext", "exact ext k", "Lean.Parser.Tactic.exact") == "ext"
    # Another theorem of the same short name, which Lean's record lists.
    simpa = ("simpa using card_dvd k", "Lean.Parser.Tactic.simpa")
    assert used("Subgroup.card_dvd", *simpa, lean_saw=["card_dvd"]) == ""
    assert used("Subgroup.card_dvd", *simpa) == "card_dvd"
    # A rule of a `rw` begins with the lemma's name, which is no tactic.
    assert used("Nat.step_up", "rw [step_up k]", "Lean.Parser.Tactic.rwSeq", part="step_up k") == "step_up"


def test_facts_a_step_names_are_given_as_they_stand_at_that_point():
    from prooflens.model import named_facts

    known = goal("g", "n = m", ("n", "Nat", False), ("hn", "1 < m", True), ("h", "n ! = m !", True),
                 ("hnm", "m ! < m !", True), ("old._@.x", "0 < n", True))

    def names(text):
        return [f["name"] for f in named_facts(text, known)]

    # In the order the text names them, once each; `h.symm` names `h`; a variable is not a fact.
    assert names("exact absurd (h.symm ▸ hnm) (lt_irrefl n) <| hn.le.trans h.le") == ["h", "hnm", "hn"]
    assert names("cases lt_irrefl _ hnm") == ["hnm"]
    # A name the step itself brings in is the new one, even where a fact of that name was known.
    assert names("intro h hn") == []
    assert names("refine ⟨fun h => ?_, fun hn => foo hn hnm⟩") == ["hnm"]
    assert names("obtain ⟨k, hn⟩ := bar h") == ["h"]
    # What follows `:=` (or `from`), and what stands before `with`, uses what is known already,
    # whatever the step goes on to call by the same name.
    assert names("have hn : 0 < m := lt_trans zero_lt_one hn") == ["hn"]
    assert names("rcases h with hn | hnm") == ["h"]
    assert names("rcases foo (hn.le.trans h.le) with hn | hn") == ["hn", "h"]
    assert names("suffices 0 ≤ n from le_antisymm (h.le) this") == ["h"]
    assert names("obtain ⟨k, hn⟩ := bar fun h => baz h hnm") == ["hnm"]
    assert names("simp") == []

    # The line gives each fact with what it says at that point of the proof.
    from handmade import stale_fact_doc

    (thm,) = stale_fact_doc().theorems
    lines = {lean: text for _, lean, text in reading(thm.root)}
    assert lines["rw [h] at hnm"] == (
        "Changes the known fact `hnm` from `n ! < m !` to `m ! < m !`; the claim is unchanged; "
        "the step names the known fact `h : n ! = m !`.")
    assert lines["cases lt_irrefl _ hnm"] == (
        "Finishes the proof of `n = m`; the step names the known fact `hnm : m ! < m !`.")
    # A rule of a rewrite that is itself a known fact is said to be that fact.
    even = {lean: text for _, lean, text in reading(load().theorems[2].root)}  # even_add_even
    assert even["hm"].endswith("; the rule is the known fact `hm : a = 2 * m`.")


def test_steps_inside_a_step_are_not_taken_for_the_proof_of_all_it_adds():
    thm = by_name(load_imo(), "imo1964_q1a")
    lines = {lean: text for _, lean, text in reading(thm.root)}
    # `decide` proves the condition `0 < 3` of the lemma, not the fact `t < 3` that the step adds.
    assert lines["have : t < 3 := Nat.mod_lt _ (by decide)"] == (
        "Adds the known fact `this : t < 3`; the claim is unchanged. The steps inside it prove only "
        "`0 < 3`, which the step needs on the way:")
    assert lines["decide"] == "Proves `0 < 3` outright; Lean records no intermediate steps for it."
    # The rules of a rewrite work on the step's own goal: nothing to add there.
    sub = next(n for n in thm.subproofs() if n.head.startswith("_ ↔ 3 ∣ n"))
    assert reading(sub)[1][2].endswith("The steps inside it:")


def test_variable_a_case_brings_in_is_new_even_under_an_old_name():
    from prooflens.model import case_patterns

    assert case_patterns("induction xs with\n  | nil => simp\n  | cons x xs ih =>\n    simp") == {
        "nil": set(), "cons": {"x", "xs", "ih"}}
    assert case_patterns("case succ k _ => omega") == {"succ": {"k"}}
    # length_append': `| cons x xs ih =>` brings in a new `xs`, the tail of the list.
    thm = load().theorems[4]
    cons = thm.nodes()["t4.1.2"]
    opening = texts(cons, thm.root.opening_goal())[0]
    assert "`x : Nat`, `xs : List Nat`, `ih : " in opening
    assert "The `xs` here is a new variable, brought in by this case; it is not the earlier `xs`." in opening
    assert "No longer available" not in opening  # the old `xs` is not listed a second time as gone
    # A fact that Lean merely re-creates under its old name is still not announced as new.
    assert not any("new variable" in text for t in load().theorems[:4] for _, _, text in reading(t.root))


def test_facts_named_after_a_nested_block_are_listed_too():
    thm = by_name(load_imo(), "imo1964_q1b")
    lines = {lean: text for _, lean, text in reading(thm.root)}
    # `have H : ... := calc ... := by ...` goes on to `_ ≡ 0 [MOD 7] := h.modEq_zero_nat`.
    line = next(text for lean, text in lines.items() if lean.startswith("have H :"))
    assert "; the step names the known fact `h : 7 ∣ 2 ^ n + 1` (its steps are set out separately below)." in line


def test_division_by_zero_is_said_to_have_a_value_in_lean():
    from prooflens.model import _notes

    said = "Lean gives it a value: for natural, integer, rational and real numbers `x / 0 = 0`."
    for formula in ("2 - 2 / ↑0 = 0", "2 / (↑0 * (↑0 + 1)) = 0", "n / 0 = 0"):
        assert said in _notes(f"To prove: `{formula}`.", {}, set())
    # A divisor that only starts with a 0, or contains one, is not zero.
    for formula in ("2 / (0 + 1) = 2", "x / 0.5 = 2 * x", "1 / 10 < 1", "a / (b * 0 + 1) = a"):
        assert _notes(f"To prove: `{formula}`.", {}, set()) == ""
    # Once in a part, like the other notes on arithmetic.
    noted = set()
    assert said in _notes("`2 / ↑0 = 0`", {}, noted) and _notes("`3 / ↑0 = 0`", {}, noted) == ""


def test_hypothesis_restated_inside_its_case_is_changed_and_not_new():
    from handmade import restated_hypothesis_doc

    (thm,) = restated_hypothesis_doc().theorems
    lines = [text for sub in thm.subproofs() for _, _, text in reading(sub)]
    restated = next(text for text in lines if "0 ≤ k + 1" in text and "ih" in text)
    # `dsimp [P] at *` gives `ih` a new identity and statement. The case's pattern names `ih`,
    # but this step does not enter the case: it is the same hypothesis, changed.
    assert restated == ("Changes the known fact `ih` from `P k` to `0 ≤ k`; "
                        "the claim becomes `0 ≤ k + 1`.")
    assert not any("new variable" in text for text in lines)


def test_mathlib_lemma_proved_by_tactics_is_not_taken_for_a_term():
    from handmade import mathlib_lemma_doc

    (thm,) = mathlib_lemma_doc().theorems
    assert not thm.pieces and thm.statement == "lemma t (n : Nat) : n + 0 ≤ n"
    assert thm.root.exact()[0]["text"] == "Given `n : Nat`. To prove: `n + 0 ≤ n`."
    # A `lemma` that is a term with a tactic block inside it still is one.
    (thm,) = mathlib_lemma_doc(as_term=True).theorems
    assert thm.pieces and thm.root.exact()[0]["text"].startswith("This proof is written as a term")


def patterns():
    """tests/fixtures/Patterns.lean: steps met on proofs ProofLens had not been tried on."""
    trace = json.loads((ROOT / "tests/fixtures/Patterns.trace.json").read_text(encoding="utf-8"))
    doc = build_document(trace, (ROOT / "tests/fixtures/Patterns.lean").read_text(encoding="utf-8"))
    def lines(thm):  # each part as the page shows it: stated against the proof's opening goal
        base = thm.root.opening_goal()
        return {it["lean"]: it["text"] for sub in thm.subproofs()
                for it in sub.exact(None if sub is thm.root else base)}

    return {thm.name: lines(thm) for thm in doc.theorems}


def test_contraposition_is_not_told_as_a_fact_that_changed():
    line = patterns()["pos_of_ne_zero'"]["contrapose! h"]
    assert line == (
        "Changes the known fact `h` from `x ≠ 0` to `x ≤ 0`; the claim becomes `x = 0`; this is a "
        "contraposition: the new `h` is the negation of the earlier claim and the new claim is the "
        "negation of the earlier `h` (both in simplified form); the earlier `h` is no longer known.")


def test_rwa_says_which_known_fact_closes_what_its_rewrites_leave():
    lines = patterns()["eq_of_add"]
    assert lines["rwa [← hba, Nat.add_comm]"] == (
        "This block as a whole proves `a = b`; after its rewrites what is left, `a + b = b`, is the known "
        "fact `hab`, and `rwa` closes it with that; the step names the known fact `hba : b + a = a`. "
        "The steps inside it:")
    # The last rewrite alone ends on a claim that "suffices"; the line above says it was proved.
    assert "it now suffices to prove the new claim" in lines["Nat.add_comm"]


def test_variable_a_pattern_brings_in_under_the_name_of_the_one_it_replaces_is_new():
    lines = patterns()
    assert lines["two_le_double"]["rcases Nat.exists_eq_add_of_le hn with ⟨n, rfl⟩"] == (
        "Changes the known fact `hn` from `2 ≤ n` to `2 ≤ 2 + n`; introduces `n : ℕ`; the `n` here is a "
        "new variable, brought in by this step; it is not the earlier `n`; the claim becomes "
        "`2 ≤ 2 + n + (2 + n)`.")
    # `induction k with | succ k ih` after `intro k`: the proof's opening goal had no `k`,
    # so only the goal the induction acted on shows that this `k` is another one.
    succ = lines["le_self_add_all"][""]  # the goal-stating lines share the key ""; the last one is the case's
    assert succ == ("Case `succ`. Besides what the proof started with: `k : ℕ`, `ih : ∀ (n : ℕ), k ≤ k + n`. "
                    "The `k` here is a new variable, brought in by this case; it is not the earlier `k`. "
                    "To prove: `∀ (n : ℕ), k + 1 ≤ k + 1 + n`.")
    assert not any("new variable" in text for text in lines["le_succ_of_le'"].values())


def test_term_a_calc_chain_starts_from_is_not_called_a_link():
    lines = patterns()["le_succ_of_le'"]
    assert lines["a"] == "The expression the calc chain starts from; there is nothing to prove for it."
    assert lines["_ ≤ b := h"].startswith("One link of the calc chain, as the author wrote it")


def test_calc_link_says_when_its_steps_prove_only_something_it_needs():
    lines = patterns()["lt_add_pos'"]
    # The block inside the link proves an argument of the lemma, `0 < b`, and not `a < a + b`.
    assert lines["_ < a + b := Nat.lt_add_of_pos_right (by omega)"] == (
        "One link of the calc chain, as the author wrote it; it states `a < a + b`; the steps written "
        "inside it prove only `0 < b`, which the link needs on the way, and not the link itself. "
        "The steps inside it:")


def test_definition_with_tactic_blocks_is_not_called_a_proof():
    lines = patterns()["twoPos"]
    assert lines[""] == "To prove: `0 < 2`."  # the block's own goal; before it, the notice:
    trace = json.loads((ROOT / "tests/fixtures/Patterns.trace.json").read_text(encoding="utf-8"))
    doc = build_document(trace, (ROOT / "tests/fixtures/Patterns.lean").read_text(encoding="utf-8"))
    two_pos = next(thm for thm in doc.theorems if thm.name == "twoPos")
    assert two_pos.pieces and two_pos.root.exact()[0]["text"].startswith("This is a definition, not a proof.")
    # A theorem that is a term keeps the other notice.
    term = next(thm for thm in load_imo().theorems if thm.pieces)
    assert term.root.exact()[0]["text"].startswith("This proof is written as a term")


def test_tactic_proof_after_open_in_keeps_its_name_and_is_not_taken_for_a_term():
    # `open Nat in theorem succ_pos'' ... := by omega`: the command starts at `open`.
    lines = patterns()
    assert "succ_pos''" in lines and "example" not in lines
    assert lines["succ_pos''"][""] == "Given `n : ℕ`. To prove: `0 < n.succ`."


def rests_doc():
    folder = Path(__file__).resolve().parent / "fixtures"
    trace = json.loads((folder / "Rests.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (folder / "Rests.lean").read_text(encoding="utf-8"))


def test_a_proof_that_uses_something_unproved_says_so():
    """Lean accepts a theorem whose lemma has an error or a sorry, and reports nothing at it."""
    doc = rests_doc()
    kinds = {t.label: [r["kind"] for r in t.rests] for t in doc.theorems}
    status = {t.label: t.status for t in doc.theorems}
    assert {n for n, k in kinds.items() if k == ["unproved"]} == {
        "uses_broken", "uses_through", "term_style", "example, line 40", "example, line 46"}
    assert {n for n, k in kinds.items() if k == ["axiom"]} == {"uses_magic", "uses_hidden"}
    assert {n for n, k in kinds.items() if k == ["compiler"]} == {"by_running"}
    # Nothing is said of a proof that stands, nor twice of one that is marked already.
    assert all(kinds[n] == [] for n in ("whole", "uses_whole", "classical", "recur", "example, line 43"))
    assert status["broken"] == "error" and status["unfinished"] == status["inner_gap"] == "incomplete"
    assert kinds["broken"] == kinds["unfinished"] == kinds["inner_gap"] == []
    # The gap is named, also where another proof stands between: that one has none of its own.
    through = next(t for t in doc.theorems if t.name == "uses_through").rests[0]["text"]
    assert "`broken` (Lean reports an error in it), which is not proved" in through and "uses_broken" not in through


def test_a_trace_from_before_says_nothing_about_what_a_proof_rests_on():
    trace = json.loads((ROOT / "tests/fixtures" / "Basics.trace.json").read_text(encoding="utf-8"))
    assert all("rests" not in d for d in trace["decls"])
    doc = build_document(trace, (ROOT / "examples/Basics.lean").read_text(encoding="utf-8"))
    assert all(t.rests == [] for t in doc.theorems)
