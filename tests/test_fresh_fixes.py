"""Rules and repairs added after ProofLens was tried on proofs it had not been tuned for.
The proofs are in tests/fixtures/Patterns.lean."""
import json
from pathlib import Path

from prooflens.explain import _fix_latex, _names_in_maths, rule_findings, sheet
from prooflens.model import build_document

ROOT = Path(__file__).resolve().parent.parent


def pattern(name):
    trace = json.loads((ROOT / "tests/fixtures/Patterns.trace.json").read_text(encoding="utf-8"))
    doc = build_document(trace, (ROOT / "tests/fixtures/Patterns.lean").read_text(encoding="utf-8"))
    return doc, next(thm for thm in doc.theorems if thm.name == name)


def found(doc, thm, text, line, reader="undergraduate"):
    sh = sheet(thm, thm.root, doc.consts)
    return " ".join(f["problem"] for f in rule_findings(sh, reader, [{"lines": [line], "text": text}]))


def test_suffices_says_which_way_its_inner_steps_argue():
    doc, thm = pattern("le_of_double")
    line = next(it["text"] for it in thm.root.exact() if it["lean"].startswith("suffices"))
    # The block after `by` derives the old claim from the new one; it does not "prove a fact
    # the step needs", which a model read as the old claim being known already.
    assert line == (
        "Replaces the claim `a ≤ b` by `2 * a ≤ 2 * b` (a backward step: nothing new is known yet, "
        "it now suffices to prove the new claim). The steps inside it prove the earlier claim "
        "`a ≤ b` from the new one, which is why the new one is enough:")


def test_integer_division_may_not_be_written_as_a_fraction():
    doc, thm = pattern("int_div_le")  # line 1: the goal `a / 2 ≤ a`, with `a : ℤ`
    assert "division of integers" in found(doc, thm, "We must show $\\frac{a}{2} \\le a$.", 1)
    assert "division of integers" in found(doc, thm, "We must show $\\frac{a}{2} \\le a$.", 1, "mathematician")
    assert "division of integers" not in found(doc, thm, "We must show $\\lfloor a / 2 \\rfloor \\le a$.", 1)
    assert "division of integers" not in found(
        doc, thm, "We must show that $\\frac{a}{2}$, rounded down, is at most $a$.", 1)
    # Line 4 (`omega`) quotes the same claim; a sentence without a fraction is left alone.
    assert "division of integers" not in found(doc, thm, "This follows by linear arithmetic.", 4)


def test_recursive_use_may_not_be_told_as_a_hypothesis():
    from handmade import recursive_doc

    doc = recursive_doc()  # line 2: `exact step_up (t k)`, where `t` is the theorem itself
    (thm,) = doc.theorems
    assert "theorem being proved itself" in found(
        doc, thm, "Applying the theorem's hypothesis for $k$ gives the claim.", 2, "mathematician")
    assert "theorem being proved itself" not in found(
        doc, thm, "This follows by the theorem itself, applied to $k$.", 2, "mathematician")
    assert "theorem being proved itself" not in found(
        doc, thm, "By induction the statement holds for $k$, which gives the claim.", 2, "mathematician")


def test_sentence_may_not_point_at_numbered_lines_nor_lack_a_subject():
    doc, thm = pattern("le_of_double")
    assert "by number (line 5)" in found(doc, thm, "As in line 5, this is linear arithmetic.", 5)
    assert "by number" not in found(doc, thm, "The inequality $2a \\le 2b$ is linear arithmetic.", 5)
    assert "no subject" in found(doc, thm, "Is run 2 times, on different goals.", 5)
    assert "no subject" not in found(doc, thm, "The step is run twice, once for each goal.", 5)


def test_calc_link_is_not_called_a_tactic_for_the_reader_learning_lean():
    doc, thm = pattern("le_succ_of_le'")  # line 4: the link `_ ≤ b := h`
    assert "link of the calc chain a tactic" in found(
        doc, thm, "The tactic `_ ≤ b := h` gives $a \\le b$ from `h`.", 4, "lean_learner")
    assert "link of the calc chain a tactic" not in found(
        doc, thm, "The link `_ ≤ b := h` gives $a \\le b$ from `h`.", 4, "lean_learner")


def test_names_and_counts_are_made_to_display_inside_formulas():
    doc, thm = pattern("int_div_le")  # it has the hypothesis `h_non_neg`
    sh = sheet(thm, thm.root, doc.consts)

    def fixed(text):
        once = _names_in_maths(text, sh)
        assert _names_in_maths(once, sh) == once  # doing it again changes nothing
        return once

    # An underscore inside a formula makes a subscript: `h_non_neg` would show as h with a small n.
    assert fixed("Given $h_non_neg : 0 \\le a$.") == "Given $\\text{h\\_non\\_neg} : 0 \\le a$."
    assert fixed("By $\\text{lt_irrefl}$.") == "By $\\text{lt\\_irrefl}$."
    # A letter with a short subscript is meant as one, and names outside formulas are left alone.
    assert fixed("Let $x_1 = a_n$, by `h_non_neg`.") == "Let $x_1 = a_n$, by `h_non_neg`."
    # Lean's `#s` and `#{j | ...}`: `#` alone does not display, and plain braces vanish.
    assert fixed("$#{j \\mid j \\in s} \\le #s$") == "$\\#\\{j \\mid j \\in s\\} \\le \\#s$"


def test_more_latex_inside_quoted_lean_code_is_turned_back_into_lean():
    assert _fix_latex("`h\\sigma : \\{x | \\sigma x ≠ x\\} ⊆ s`") == "`hσ : {x | σ x ≠ x} ⊆ s`"
    assert _fix_latex("`A \\simeq (B \\hookrightarrow C)` and `\\mathbb{P} S < 1 / 2`") == (
        "`A ≃ (B ↪ C)` and `ℙ S < 1 / 2`")


def test_sentence_for_too_many_lines_is_asked_for_again_in_pieces(monkeypatch):
    from prooflens import explain
    from test_explain import OK, ScriptedModel, and_swap, item

    monkeypatch.setattr(explain, "MAX_LINES_PER_ITEM", 3)
    monkeypatch.setattr(explain, "LINES_PER_PIECE", 2)
    doc, thm = and_swap()  # lines: 1 the goal, 2 intro h, 3 constructor, 4 exact h.2, 5 exact h.1
    whole = {"title": "Swap", "items": [item("Assume it, split, and read off both halves.", 2, 3, 4, 5)]}
    first = {"text": "Assume $p \\land q$; it suffices to prove $q$ and $p$ separately."}
    second = {"text": "Both are parts of the assumption."}
    # Requests: write, repair (the rules object to four lines in one item; the answer stays),
    # then for each piece of two lines: the sentence for it, and its review.
    model = ScriptedModel([whole, whole, first, OK, second, OK])

    answer, findings = explain.explain_subproof(model, thm, thm.root, "lean_learner", doc.consts)

    asked = [turns[0]["content"] for turns in model.requests[2::2]]
    assert all("It restated 4 lines at once" in text for text in asked)
    assert "line 2:" in asked[0] and "line 3:" in asked[0] and "line 4:" not in asked[0]
    assert "line 4:" in asked[1] and "line 5:" in asked[1] and "line 3:" not in asked[1]
    goal, one, two = answer["items"]
    assert goal["fixed"] and (one["text"], one["lines"]) == (first["text"], [1, 2])
    assert (two["text"], two["lines"]) == (second["text"], [3, 4]) and findings == []


def test_embedding_arrow_and_digits_of_a_long_number_are_kept():
    from handmade import embedding_doc

    doc = embedding_doc()  # line 1: the goal `‖Fin 23 ↪ Fin 365‖ = 42200819302092359872395663`
    (thm,) = doc.theorems

    def said(text):
        return found(doc, thm, text, 1, "lean_learner")

    # All maps from 23 things to 365 are far more than the injective ones.
    assert "injective maps" in said("We count $\\|Fin 23 \\to Fin 365\\|$.")
    assert "injective maps" not in said("We count $\\|Fin 23 \\hookrightarrow Fin 365\\|$.")
    assert "injective maps" not in said("We count the injective maps from 23 things to 365.")
    # A number in quoted code with digits doubled (here "359872" twice) is another number.
    assert "occurs nowhere" in said("The goal is `‖Fin 23 ↪ Fin 365‖ = 42200819302092359872359872395663`.")
    assert "occurs nowhere" not in said("The goal is `‖Fin 23 ↪ Fin 365‖ = 42200819302092359872395663`.")


def lines_of(name):
    doc, thm = pattern(name)
    return {it["lean"]: it["text"] for sub in thm.subproofs()
            for it in sub.exact(None if sub is thm.root else thm.root.opening_goal())}


def test_goal_that_asks_for_an_object_is_not_called_a_claim_to_prove():
    # `Fin 2 ≃ Fin 2` is not a statement: a bijection is to be given.
    lines = lines_of("twoToTwo")
    assert lines[""] == ("To give: an element of `Fin 2 ≃ Fin 2` (this goal asks for an object, "
                         "not for the proof of a statement).")
    assert lines["exact Equiv.refl _"] == "Gives the element of `Fin 2 ≃ Fin 2` that is asked for."
    # A step that turns a statement into such a request says so, and stays a backward step.
    step = lines_of("card_eq_card'")["apply Fintype.card_congr"]
    assert step == (
        "Replaces the claim `Fintype.card (Fin 2) = Fintype.card (Fin 2)` by an element of "
        "`Fin 2 ≃ Fin 2`, which is to be given (an object, not the proof of a statement) "
        "(a backward step: nothing new is known yet, it now suffices to do that).")
    # A statement is still a claim that is proved.
    assert lines_of("le_of_double")["omega"].startswith("Proves `")


def test_calc_link_justified_by_a_term_says_what_it_states():
    lines = lines_of("lt_succ_via_pred")
    # Lean keeps no goal for this link; the extractor records the relation it stands for,
    # and the note on the subtraction, which occurs nowhere else before it, comes with it.
    assert lines["_ ≤ n - 1 := Nat.le_sub_one_of_lt h"] == (
        "One link of the calc chain, as the author wrote it; it states `k ≤ n - 1`; Lean records no "
        "goals for it; the link names the known fact `h : k < n`. Notation: A `-` between natural "
        "numbers, here and below, stops at 0 (`2 - 5 = 0`).")
    assert "Notation" not in lines["_ < n + 1 :="]  # said once in the part
    assert "it states `a < a + b`; the steps written inside it prove only `0 < b`" in (
        lines_of("lt_add_pos'")["_ < a + b := Nat.lt_add_of_pos_right (by omega)"])


def test_note_on_rounding_division_says_when_another_division_is_exact():
    goal = lines_of("floor_half")[""]  # `⌊↑n / 2⌋ = n / 2`: a rational `/` and an integer one
    assert "A `/` between integers, here and below, gives an integer (it rounds). Not every `/` here " \
           "is of that kind: a formula has one that rounds and one that divides exactly" in goal
    # Where every `/` rounds, the note stays as it was.
    assert lines_of("int_div_le")[""].endswith("gives an integer (it rounds).")


def test_fact_named_on_several_goals_is_given_as_it_stands_in_each():
    # After `rcases h with h | h` the two goals each have an `h`, and they say different things.
    line = lines_of("or_swap'")["exacts [Or.inr h, Or.inl h]"]
    assert line == ("Finishes 2 goals at once: `q ∨ p`; `q ∨ p`; the step names the known fact `h` "
                    "(`p` in goal 1, `q` in goal 2).")
    # One goal, one statement: as before.
    assert lines_of("eq_zero_of_bounds")["exact hpos 0"].endswith(
        "the step names the known fact `hpos : ∀ (x : ℕ), 0 ≤ f x`.")


def test_term_after_from_names_what_is_known():
    line = lines_of("eq_zero_of_bounds")["suffices 0 ≤ f 0 from le_antisymm (hnp 0) this"]
    assert line.endswith("the step names the known fact `hnp : ∀ (x : ℕ), f x ≤ 0`.")


def test_step_run_again_on_what_it_left_says_how_often():
    lines = lines_of("mem_last")
    assert lines["apply Or.inr"].startswith(
        "Is run 3 times, each time on the goal the run before left; taken together it replaces the "
        "claim `x ∈ {1, 2, 3, x}` by `x ∈ {x}`")
    assert lines["iterate 3"].startswith("Replaces the claim `x ∈ {1, 2, 3, x}` by `x ∈ {x}`")


def test_name_lean_now_shows_differently_is_a_renaming_and_changes_no_fact():
    line = lines_of("ne_nil_of_length_eq")["cases l2"]
    cons = line.split("(2) case cons.cons: ")[1]
    # The new `head✝`, `tail✝` push the earlier ones to `head✝¹`, `tail✝¹`. `hl` is about the
    # earlier ones and has not changed; only `h`, which mentioned `l2`, has.
    assert "the earlier `head✝` is now shown as `head✝¹`, the earlier `tail✝` is now shown as `tail✝¹`" in cons
    assert "`hl`" not in cons
    # What `h` said before is told in the names of now: `head✝` alone is the new one.
    assert cons.startswith("changes the known fact `h` from `(head✝¹ :: tail✝¹).length = l2.length` to "
                           "`(head✝¹ :: tail✝¹).length = (head✝ :: tail✝).length`")


def test_inside_conv_what_is_in_focus_is_not_a_claim_to_prove():
    lines = lines_of("conv_lhs_example")
    # The block as a whole does replace the claim; its inner steps only rewrite a part of it.
    assert lines["conv_lhs =>"] == (
        "Replaces the claim `a + 0 = b` by `a = b` (a backward step: nothing new is known yet, it now "
        "suffices to prove the new claim). The steps inside it rewrite a part of the claim: what they "
        "work on is an expression in focus, not a claim:")
    assert lines[""] == ("In focus, inside `conv`: `a + 0`. The steps below work on this expression: "
                         "they rewrite it, or move to a part of it. It is not a claim to prove.")
    assert lines["rw [Nat.add_zero]"] == "Changes what is in focus from `a + 0` to `a`."
    # Moving the focus is told the same way, and a fact the rewrite names is still listed.
    lines = lines_of("conv_enter_example")
    assert lines["enter [1, 2]"].startswith("Changes what is in focus from `a + b = a + c` to `b`.")
    assert lines["rw [h]"] == "Changes what is in focus from `b` to `c`; the step names the known fact `h : b = c`."
    assert not any("suffices to prove" in text or "To prove" in text
                   for lean, text in lines.items() if lean not in ("conv =>",) and "Given" not in text)


def test_fact_printed_as_before_is_not_told_as_changed_when_a_variable_is_shadowed():
    # `intro x` shadows the theorem's `x`. `hf : ∀ x, 0 ≤ x` binds an `x` of its own and is
    # printed as before; `h : 0 < x` is now printed `0 < x✝`, which is no change either.
    line = lines_of("shadow_example")["intro x"]
    assert line == "Introduces `x : ℕ`; the earlier `x` is now shown as `x✝`; the claim becomes `0 ≤ x`."


def test_repeated_step_whose_last_run_changes_nothing_does_not_finish_anything():
    line = lines_of("repeat_example")["rw [Nat.add_zero]"]
    assert line.startswith("Is run 2 times, each time on the goal the run before left (the last one changes "
                           "nothing); taken together it replaces the claim `a + 0 + 0 = b` by `a = b`")


def test_steps_inside_a_refine_that_leaves_one_direction_prove_the_other():
    line = lines_of("iff_example")["refine ⟨fun h ↦ ?_, fun h ↦ by exact hqp h⟩"]
    # The `h : p` the step adds is the assumption of the direction left open; the inner steps
    # prove `p` too, but from `q`: the other direction, not "that fact".
    assert line.endswith("the other direction, from `q` to `p`, is proved by this step itself. "
                         "The steps inside it prove the other direction:")


def test_intro_with_several_names_is_one_step_and_case_gives_a_fact_its_name():
    lines = lines_of("case_rename")
    assert lines["intro hpq hp"] == "Adds the known facts `hpq : p ∨ q`, `hp : p → q`; the claim becomes `q`."
    # `case inl h =>` names the fact Lean had shown as `h✝`; the step below uses that name.
    doc, thm = pattern("case_rename")
    texts = [it["text"] for it in thm.root.exact()]
    at = next(i for i, text in enumerate(texts) if text.startswith("Case `inl`: this block"))
    assert texts[at + 1] == "The earlier `h✝` is now shown as `h`. To prove: `q`."
    assert texts[at + 2].endswith("the step names the known facts `hp : p → q`, `h : p`.")


def test_block_around_a_repeated_step_does_not_call_a_stage_of_the_claim_a_side_goal():
    # `repeat rw [Nat.add_zero]`: the runs work on one claim, stage by stage. The line of the
    # `repeat` must not say its inner steps "prove only" the stage in between.
    line = lines_of("repeat_example")["repeat"]
    assert line.endswith("it now suffices to prove the new claim). The steps inside it:")


def test_do_block_put_on_one_line_keeps_its_statements_apart():
    from prooflens.model import _one_line

    printed = ("foldlM f b l =\n  foldl\n    (fun mb a => do\n      let b ← mb\n      f b a)\n    (pure b) l")
    # Joined by spaces, `do let b ← mb f b a` would bind `b` to `mb f b a`.
    assert _one_line(printed) == "foldlM f b l = foldl (fun mb a => do let b ← mb; f b a) (pure b) l"
    nested = "do\n  let x ← a\n  if c then do\n    g x\n    h x\n  pure x"
    assert _one_line(nested) == "do let x ← a; if c then do g x; h x; pure x"
    assert _one_line("a +\n    b = c") == "a + b = c"


def test_do_block_after_an_opening_bracket_is_kept_apart_too():
    from prooflens.model import _one_line

    printed = "∀ (mb : m β),\n  (do\n      let b ← mb\n      foldlM f b l) =\n    foldl g mb l"
    assert _one_line(printed) == "∀ (mb : m β), (do let b ← mb; foldlM f b l) = foldl g mb l"
    assert _one_line("undo\n  x\n  y") == "undo x y"  # a name that ends in "do" opens no block
