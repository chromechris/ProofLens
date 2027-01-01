"""Repairs made after ProofLens was tried on long proofs: Mathlib's own, of 30 to 300 lines.
The proofs are small ones of the same kinds, at the end of tests/fixtures/Patterns.lean, and in Names.lean
those where names and facts change on the way."""
import json
import re
from pathlib import Path

import pytest

from prooflens import principles
from prooflens.model import (_compare, _delta, _instance, _limit_notes, _new_under_old_name, _notes, _today, _whatever_named, _with_names,
                             build_document, case_patterns, quoted_traps)

FIXTURES = Path(__file__).resolve().parent / "fixtures"


def recorded(name):
    trace = json.loads((FIXTURES / f"{name}.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (FIXTURES / f"{name}.lean").read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def doc():
    return recorded("Patterns")


@pytest.fixture(scope="module")
def names():
    return recorded("Names")


def lines(doc, name):
    """Every line of the Exact reading of a proof, part after part: (depth, step, text)."""
    thm = next(t for t in doc.theorems if t.name == name)
    assert thm.status == "verified"
    base = thm.root.opening_goal()
    return [(it["depth"], " ".join(it["lean"].split()), it["text"])
            for part in thm.subproofs() for it in part.exact(None if part is thm.root else base)]


def line(doc, name, step):
    found = [text for _, lean, text in lines(doc, name) if lean == step]
    assert len(found) == 1, (step, lines(doc, name))
    return found[0]


BACKWARD = "(a backward step: nothing new is known yet, it now suffices to prove the new claim)"


def test_a_rule_of_a_rewrite_is_told_although_a_block_of_steps_stands_in_it(doc):
    # The rule was once left out, and only the block inside it told: the claim was `a * c / c = b`,
    # `0 < c` was proved, and in the next line the claim was `a = b`, with nothing said about why.
    assert lines(doc, "rw_block_in_a_rule")[2:] == [
        (1, "Nat.mul_div_cancel a (by omega)", f"Replaces the claim `a * c / c = b` by `a = b` {BACKWARD}. "
                                               "The steps inside it prove only `0 < c`, which the step needs on the way:"),
        (2, "omega", "Proves `0 < c` outright; Lean records no intermediate steps for it."),
        (1, "h", f"Replaces the claim `a = b` by `b = b` {BACKWARD}; the rule is the known fact `h : a = b`."),
        (1, "rfl -- tried automatically by rw once the rewrites are done", "Finishes the proof of `b = b`."),
    ]


@pytest.mark.parametrize("name, step", [
    ("rw_block_in_the_only_rule", "rw [Nat.mul_div_cancel a (by omega)]"),
    ("nth_rw_block_in_a_rule", "nth_rw 1 [Nat.mul_div_cancel a (by omega)]"),
    ("simp_rw_block_in_a_rule", "simp_rw [Nat.mul_div_cancel a (by omega : 0 < c)]"),
])
def test_a_rewrite_with_one_rule_says_itself_what_the_rule_does(doc, name, step):
    told = lines(doc, name)
    assert told[1] == (0, step, f"Replaces the claim `a * c / c = b` by `a = b` {BACKWARD}. "
                                "The steps inside it prove only `0 < c`, which the step needs on the way:")
    assert [(depth, lean) for depth, lean, _ in told[2:]] == [(1, "omega"), (0, "exact h")]


def test_the_closing_step_of_a_rewrite_names_the_tactic_that_was_used(doc):
    assert line(doc, "grw_block_in_a_rule", "rfl -- tried automatically by grw once the rewrites are done") == \
        "Finishes the proof of `b + 1 ≤ b + 1`."
    assert line(doc, "condition_with_variables", "rfl -- tried automatically by rw once the rewrites are done")


def test_what_a_rule_of_grw_asks_for_is_a_side_condition(doc):
    # `h : 0 < c → a ≤ b`: `0 < c` was once told as what the claim was replaced by.
    assert line(doc, "grw_condition", "grw [h]") == (
        "Finishes the proof of `a + 1 ≤ b + 1`, except that a side condition of the rewrite remains to be proved: `0 < c`; "
        "the step names the known fact `h : 0 < c → a ≤ b`. The steps inside it:")


def test_a_rewrite_in_a_part_of_a_known_fact_is_not_told_as_one_in_the_claim(doc):
    assert line(doc, "conv_at_example", "conv_lhs at h =>") == (
        "Changes the known fact `h` from `a * c / c = b` to `a = b`; the claim is unchanged. The steps inside it rewrite "
        "a part of the known fact `h`: what they work on is an expression in focus, not a claim:")
    assert "rewrite a part of the claim:" in " ".join(text for _, _, text in lines(doc, "conv_lhs_example"))


def test_what_was_left_open_in_a_claim_is_said_to_be_filled_in(doc):
    # `apply le_trans` leaves `a ≤ ?b` and `?b ≤ c`; `exact h2 : b ≤ c` for the second makes the first `a ≤ b`.
    told = lines(doc, "open_place_in_a_row")
    assert "by `a ≤ ?b`" in told[1][2] and "Notation: A name that begins with `?` stands for something left open here" in told[1][2]
    at = next(i for i, (_, lean, _) in enumerate(told) if lean == "exact h2")
    assert told[at + 1] == (0, "", "Case `a`. To prove: `a ≤ b`. What was left open in this claim has been filled in since.")
    block = next(text for _, lean, text in lines(doc, "open_place") if lean == "·")
    assert block == ("Case `a`: this block as a whole proves `a ≤ b`; what was left open in this claim has been filled in since "
                     "(its steps are set out separately below).")
    # Where nothing was open nothing is said of it.
    assert not any("filled in" in text for _, _, text in lines(doc, "many_runs") + lines(doc, "grw_condition"))


@pytest.mark.parametrize("formula, open_", [
    ("a ≤ ?b", True), ("s.card * ?m.24 = n", True), ("f ?refine_2.N 0", True), ("?m.23 i = 0", True),
    ("l[i]? = some a", False), ("l.head? = none", False), ("l.find? p = none", False), ("(l ++ m).getLast? = x", False),
])
def test_a_question_mark_that_is_part_of_a_name_leaves_nothing_open(formula, open_):
    assert ("open" in quoted_traps(f"To prove: `{formula}`.", {})) == open_


def test_a_side_condition_is_told_with_the_variables_it_speaks_of(doc):
    # The condition is about any `i` of the sum, which the claim does not know.
    assert line(doc, "condition_with_variables", "rw [Finset.sum_congr rfl fun i hi ↦ ?_]") == (
        "Finishes the proof of `∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, g i`, except that a side condition of the "
        "rewrite remains to be proved: `f i = g i`, given `i : ℕ`, `hi : i ∈ Finset.range n`. The steps inside it:")


def test_a_number_that_a_rewrite_still_needs_is_not_told_as_a_statement_to_prove(doc):
    told = line(doc, "still_to_be_given", "Finset.sum_const_nat")
    assert "a side condition of the rewrite remains to be proved: `∀ x ∈ s, f x = ?m." in told
    assert "; the rewrite still has to be given an element of `ℕ`." in told and "2 side conditions" not in told
    closing = line(doc, "still_to_be_given", "rfl -- tried automatically by rw once the rewrites are done")
    assert re.fullmatch(r"Finishes 2 goals at once: `s\.card \* \?m\.\d+ = s\.card \* 2`; to give an element of `ℕ`\.", closing)


def test_the_patterns_of_a_step_are_no_steps_of_their_own(doc):
    assert lines(doc, "intro_pattern")[1:] == [
        (0, "intro k ⟨u, hu, hk⟩", "Introduces `k u : ℕ`; adds the known facts `hu : p u`, `hk : k < u`; the claim becomes `∃ v, k < v`."),
        (0, "exact ⟨u, hk⟩", "Finishes the proof of `∃ v, k < v`; the step names the known fact `hk : k < u`.")]
    assert [lean for _, lean, _ in lines(doc, "eventually_pattern")] == ["", "filter_upwards [h] with x (hx : 0 < f x)", "exact hx.ne'"]


def test_a_goal_that_was_only_counted_is_stated_when_the_proof_turns_to_it(doc):
    # `intro x` runs on five goals and tells of four. What the fifth is about would otherwise never be said.
    told = lines(doc, "many_runs")
    assert "is not listed here" in told[3][2] and "the other 1" not in told[3][2] and "`p 4 x`" not in told[3][2]
    assert told[-2:] == [
        (0, "", "Case `refine_5`. New here: `x : ℕ`. To prove: `p 4 x`."),
        (0, "exact h 4 x", "Finishes the proof of `p 4 x`; the step names the known fact `h : ∀ (i x : ℕ), p i x`.")]
    assert [text.split(":")[0] for _, lean, text in told if lean.startswith("exact")] == [
        "Case `refine_1`", "Case `refine_2`", "Case `refine_3`", "Case `refine_4`", "Finishes the proof of `p 4 x`; the step names the known fact `h "]


# --- names and facts that change on the way


def openings(doc, name):
    """The lines that state a goal, without a step."""
    return [text for _, lean, text in lines(doc, name) if not lean]


def test_every_part_of_a_case_says_that_its_letter_is_a_new_one(names):
    # The new `n` was once told where the case begins, or not at all, and the parts within read as if about the old one.
    new = "The `n` here is a new variable, brought in by an earlier step; it is not the earlier `n`."
    case, left, right = openings(names, "same_letter_again")[2:]
    for text, label, claim in ((case, "succ", "p (n + 1) ∧ 0 < n + 1 + 1"), (left, "succ.left", "p (n + 1)"), (right, "succ.right", "0 < n + 1 + 1")):
        assert text == (f"Case `{label}`. Besides what the proof started with: `n : ℕ`, `ih : 0 < n + 1 → p n ∧ 0 < n + 1`, "
                        f"`hn : 0 < n + 1 + 1`. {new} No longer available: `hn : 0 < n + 1`. To prove: `{claim}`.")


def test_a_case_without_a_name_brings_in_names_all_the_same(names):
    assert openings(names, "same_letter_by_a_rule")[1] == (  # `| _ x ih =>`
        "Case `ind`. New here: `x : ℕ`, `ih : ∀ m < x, p m`. The `x` here is a new variable, brought in by this case; "
        "it is not the earlier `x`. To prove: `p x`.")


def test_a_case_may_use_greek_letters(names):
    assert case_patterns("  | cons α ls ih => simp\n  | adjoin_simple K β ih => exact ih") == {
        "cons": {"α", "ls", "ih"}, "adjoin_simple": {"K", "β", "ih"}}
    assert openings(names, "greek_names")[3] == (
        "Case `cons`. Besides what the proof started with: `α : ℕ`, `l : List ℕ`, `ih : p l`. The `l` here is a new variable, "
        "brought in by this case; it is not the earlier `l`. The earlier `α` is now shown as `α✝`. To prove: `p (α :: l)`.")


def test_a_new_fact_is_not_called_a_variable(names):
    assert openings(names, "fact_of_the_same_name")[1] == (
        "Case `succ`. Besides what the proof started with: `n : ℕ`, `hn : 5 ≤ n`, `ih : 3 ≤ n`. The `hn` here is a new fact, "
        "brought in by this case; it is not the earlier `hn`. No longer available: `hn : 5 ≤ n✝`. The earlier `n` is now "
        "shown as `n✝`. To prove: `3 ≤ n + 1`.")


def test_what_is_gone_is_told_in_the_names_of_today(names):
    # Not "`x : Fin n` is no longer available", where `n` is a number below the earlier `n` by now.
    assert line(names, "gone_in_the_names_of_today", "obtain ⟨n, rfl⟩ : ∃ m : Fin n, m = x := ⟨x, rfl⟩") == (
        "Introduces `n : Fin n✝`; `x : Fin n✝` is no longer available; the earlier `n` is now shown as `n✝`; "
        "the claim is the same, now shown as `0 < n✝`.")
    assert line(names, "fact_gone_in_the_names_of_today", "obtain ⟨k, rfl⟩ := h") == (
        "Changes the known fact `hk` from `2 ≤ k` to `2 ≤ k + 2`; introduces `k : ℕ`; the `k` here is a new variable, brought "
        "in by this step; it is not the earlier `k`; `h : ∃ m, m + 2 = k` is no longer available; the claim becomes `0 < k + 2`.")


def test_a_thing_of_the_same_name_is_another_thing(names):
    # Not "changes the type of `x`": the number is not the class of numbers.
    assert line(names, "another_thing", "obtain ⟨x, rfl⟩ := Quotient.exists_rep x") == (
        "Introduces `x : ℕ`; the `x` here is a new variable, brought in by this step; it is not the earlier `x`; "
        "the claim becomes `∃ a, ⟦a⟧ = ⟦x⟧`.")


def test_a_thing_is_not_gone_where_only_its_type_reads_otherwise(names):
    assert openings(names, "of_another_number")[1] == (
        "Case `inl`. Besides what the proof started with: `x : Fin 5`. No longer available: `p : ℕ`, `h : p = 5 ∨ p = 6`. "
        "To prove: `0 < 5`.")


def test_a_rewrite_in_one_fact_leaves_those_behind_it_what_they_were(names):
    assert openings(names, "behind_a_rewrite")[2] == (
        "Case `right`. Besides what the proof started with: `h1 : b < c`. No longer available: `h1 : a < c`. To prove: `c < d`.")


def test_a_fact_has_not_changed_where_lean_only_needs_another_letter(names):
    # `h : ∑ j, f n j = 0` is printed `∑ j_1, f j j_1 = 0` once `n` is called `j`. It was once told as changed
    # "from `∑ j, f j j = 0`", which it never said.
    assert line(names, "own_letter", "rename' n => j") == (
        "The earlier `n` is now shown as `j`; the claim is the same, now shown as `∑ k ∈ Finset.range 3, f j k = 0`.")


def test_a_theorem_is_not_taken_for_another_one_of_the_same_short_name(names):
    # In the proof of the protected `Names.mul_comm`, `mul_comm` is Mathlib's.
    assert line(names, "Names.mul_comm", "simp [add_comm, mul_comm]") == (
        "Proves `a + b = b + a` outright; Lean records no intermediate steps for it.")
    assert "`ends_by_itself` here is the theorem being proved itself, used on other values (a recursive use)" in line(
        names, "ends_by_itself", "have h3 := ends_by_itself p h0 h (n - 1)")


@pytest.mark.parametrize("name", ["ends_by_itself", "ends_with_a_proof"])
def test_a_proof_by_tactics_is_none_by_a_term_for_telling_why_it_ends(names, name):
    given = "Given `p : ℕ → Prop`, `h0 : p 0`, `h : ∀ (n : ℕ), p n → p (n + 1)`, `n : ℕ`. To prove: `p n`."
    assert openings(names, name)[0] == given
    thm = next(t for t in names.theorems if t.name == name)
    named, told = principles.headings(thm), []
    for part in thm.subproofs():
        told += [h["text"]["exact"]["name"] for h in named(part, part.exact(None if part is thm.root else thm.root.opening_goal()))]
    assert told[0] == "Proof by induction" and ("Why the recursion comes to an end · Automatic proof" in told) == (name == "ends_with_a_proof")


def test_the_note_on_a_limit_has_a_letter_of_its_own(names):
    note = "Notation: `Tendsto {0} Filter.atTop (nhds 0)` means that `{0}` converges to `0` as its argument tends to infinity."
    first, _, last = (text for _, _, text in lines(names, "limit_letter"))
    # `f` is a number in this proof. Where the formula is about `u` the note speaks of `u`, and else of `g`.
    assert first.endswith(note.format("u")) and last.endswith(note.format("g"))
    formula = "`Tendsto (fun n => a n) atTop (𝓝 0)`"
    assert "`Tendsto f atTop (𝓝 0)` means that `f`" in _limit_notes(formula)
    assert "`Tendsto g atTop (𝓝 0)` means that `g`" in _limit_notes(formula, frozenset("f"))
    assert "`Tendsto F atTop (𝓝 0)` means that `F`" in _limit_notes(formula, frozenset("fg"))


@pytest.mark.parametrize("text, shown_as, now", [
    ("p n → q n.succ", {"n": "k"}, "p k → q k.succ"),
    ("n = k", {"n": "k", "k": "n"}, "k = n"),
    ("a.n = n", {"n": "k"}, "a.n = k"),
    # What the text brings in itself keeps its name,
    ("∃ n, n < m", {"n": "k"}, "∃ n, n < m"),
    ("(fun x => s • x) x", {"x": "y"}, "(fun x => s • x) y"),
    # and gets another one where a name of today would be taken for it.
    ("∑ j, f n j = 0", {"n": "j"}, "∑ j_1, f j j_1 = 0"),
    ("∑ j ∈ s n, ∑ j ∈ t j, f n j = g n", {"n": "j"}, "∑ j_1 ∈ s j, ∑ j_1 ∈ t j_1, f j j_1 = g j"),
    ("(∑ j, f j) = ∑ j, g n j", {"n": "j"}, "(∑ j, f j) = ∑ j_1, g j j_1"),
    ("{x | x < n} ⊆ s n", {"n": "x"}, "{x_1 | x_1 < x} ⊆ s x"),
    ("∑ j, g n j j_1", {"n": "j"}, "∑ j_2, g j j_2 j_1"),
])
def test_names_are_replaced_only_where_they_mean_the_thing(text, shown_as, now):
    assert _with_names(text, shown_as) == now


def test_an_old_statement_is_left_as_it_was_where_the_names_of_today_would_mix_it_up():
    assert _today("k ∈ s n", [("n", "m")]) == "k ∈ s m"
    assert _today("k ∈ s k✝", [("k✝", "k")]) == "k ∈ s k✝"  # `k ∈ s k` says something else


def test_statements_that_differ_in_the_letters_they_bring_in_say_the_same():
    assert _whatever_named("fun j => f j") == _whatever_named("fun j_1 => f j_1") != _whatever_named("fun j => g j")
    assert _whatever_named("∀ x, ∃ y, p x y") == _whatever_named("∀ a, ∃ b, p a b") != _whatever_named("∀ x, ∃ y, p y x")


def test_a_type_that_says_the_same_of_another_number():
    assert _instance("Fin n → ℕ", "Fin (k + 1) → ℕ", ["n"]) and _instance("Fin p", "Fin 5", ["p"])
    assert _instance("M n n", "M 5 5", ["n"]) and not _instance("M n n", "M 5 6", ["n"])
    assert not _instance("Fin n → ℕ", "Fin (k + 1) → ℤ", ["n"]) and not _instance("Fin n", "Fin n", [])


def test_a_note_on_what_kind_of_numbers_are_meant_is_told_where_the_formula_is_shown():
    # `simp [hp]` inside a step, or the proof of `x ≠ 0` that stands behind a `⋯`: the note spoke of a formula the reader never saw.
    table = {"u = f ⋯": {"hidden\t↑p = 0\tℚ_[p]"}, "¬↑p = 0": {"hidden\t↑p = 0\tℚ_[p]"}}
    noted = set()
    assert _notes("Replaces the claim `a = b` by `u = f ⋯`.", table, noted) == "" and not noted
    assert "`↑p = 0` is a statement about elements of `ℚ_[p]`" in _notes("Adds the known fact `h : ¬↑p = 0`.", table, noted)
    assert _notes("Adds the known fact `h : ¬↑p = 0`.", table, noted) == ""  # once is enough
    # A bound variable that goes by another name there is told by that name.
    table = {"∀ i_1 ∈ {i, j}, 1 i_1 = 0": {"hidden\t1 i = 0\tR"}}
    assert "`1 i_1 = 0` is a statement about elements of `R`" in _notes("Adds the known fact `h : ∀ i_1 ∈ {i, j}, 1 i_1 = 0`.", table, set())


def test_a_note_on_a_sign_is_told_where_the_sign_is_shown():
    table = {"P ⋯": {"natSub", "natDiv"}, "P (n - 1)": {"natSub"}, "P (n / 2)": {"natDiv", "natSub"}}
    assert quoted_traps("`P ⋯`", table) == set()
    assert quoted_traps("`h : P (n - 1)`", table) == {"natSub"}
    assert quoted_traps("`P (n / 2)`", table) == {"natDiv"}


def hyp(name, kind, fvar, prop=True):
    return {"name": name, "type": kind, "fvar": fvar, "isProp": prop}


def test_a_fact_whose_letters_lean_renamed_has_not_changed():
    """`∑ j, f n j = 0` is printed with another letter where `n` is called `j` by now: nothing new, and nothing gone."""
    before = [hyp("n", "ℕ", "f1", False), hyp("h", "∑ j, f n j = 0", "f2")]
    after = [hyp("j", "ℕ", "f1", False), hyp("h", "∑ j_1, f j j_1 = 0", "f2")]
    assert _compare(before, after) == ([], [], [("n", "j")])
    changed = [hyp("j", "ℕ", "f1", False), hyp("h", "∑ j_1, f j j_1 = 1", "f2")]
    new, gone, _ = _compare(before, changed)
    assert [h["type"] for h in new] == ["∑ j_1, f j j_1 = 1"] and [h["type"] for h in gone] == ["∑ j, f n j = 0"]


def test_the_same_words_about_something_else_are_a_new_fact():
    """`hx : 0 < x` where `x` is another number by now: it is not told as the change of a fact."""
    goal = lambda *hyps: {"id": "g", "tag": None, "target": "p", "pretty": "p", "traps": [], "hyps": list(hyps)}  # noqa: E731
    told = _delta(goal(hyp("x", "ℕ", "f1", False), hyp("hx", "0 < x", "f2")), goal(hyp("x", "ℤ", "f3", False), hyp("hx", "0 < x", "f4")), False)
    assert "changes the known fact" not in told and "adds the known fact `hx : 0 < x`" in told


def test_several_new_things_of_the_same_names_are_told_together():
    hyps = [hyp("x", "ℕ", "f1", False), hyp("y", "ℕ", "f2", False), hyp("h", "x < y", "f3")]
    assert _new_under_old_name(["x", "y", "h"], hyps) == [
        "The `x`, `y` here are new variables, brought in by this case; they are not the earlier ones",
        "The `h` here is a new fact, brought in by this case; it is not the earlier `h`"]


def test_what_the_steps_inside_prove_is_not_the_fact_that_is_assumed():
    """With `Iff.not` one direction assumes `p` and the other one, proved inside the step, ends in `p`. It was told as the proof of
    what is assumed."""
    from handmade import denied_iff_doc
    (thm,) = denied_iff_doc().theorems
    (told,) = [it["text"] for it in thm.root.exact(None) if it["lean"].startswith("refine")]
    assert "Adds the known fact `h : p`" in told and "prove that fact" not in told
    assert "The steps inside it prove only `p`" in told
