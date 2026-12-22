"""The checks that compare a sentence with Lean's own lines: each has to catch the wrong
sentence it was made for (all but a few are from the audit of 30 unseen proofs) and leave
correct ones alone."""
import json

import pytest
from handmade import composition_doc, primed_dagger_doc

from prooflens import compose, names
from prooflens.explain import (_settled, _with_conditions, brought_up_to_date, explain_subproof,
                               sentence_problems, sheet)

LIFT = "Proves `lift m x ≫ γ = f ∧ x = g ↔ x = g ∧ lift m x ≫ γ = f` outright."
NESTED = "By `(lift m x ≫ leftSMul M X) ≫ fst X X = lift (m • x) x ≫ fst X X`."
INCL = "Adds the known fact `ht : t ≫ (relativeCellComplexιObj I κ f).incl.app j = g`."
AFTER = "Replaces the claim `∃ χ, Nontrivial (weightSpace V ⇑χ)` by `Nontrivial (weightSpace V ⇑(χ ∘ₗ toEndo))`."


# --- the order of a composition ------------------------------------------------------------------

@pytest.mark.parametrize("line, said, right", [
    (LIFT, r"$\operatorname{lift}(m, x) \circ \gamma = f \land x = g$",
     r"$\gamma \circ \operatorname{lift}(m, x) = f \land x = g$"),
    (NESTED, r"$(\text{lift } m \ x \circ \text{leftSMul } M \ X) \circ \text{fst } X \ X$",
     r"$\text{fst } X \ X \circ (\text{leftSMul } M \ X \circ \text{lift } m \ x)$"),
    (INCL, r"the form $t \circ \text{incl}_j = g$.", r"the form $\text{incl}_j \circ t = g$."),
    (AFTER, r"to $\text{toEndo} \circ \chi$", r"to $\chi \circ \text{toEndo}$"),  # Lean's ∘ turned round
    ("`F ⋙ G = H`", r"$F \circ G = H$", r"$G \circ F = H$"),
])
def test_a_composition_in_the_wrong_order_is_turned_round(line, said, right):
    assert "wrong order" in compose.problem(said, line, "")
    assert compose.put_right(said, line, "", keep_lean_order=False) == right
    assert compose.problem(right, line, "") == ""
    assert compose.put_right(right, line, "", keep_lean_order=False) == right  # and stays as it is


def test_the_reader_learning_lean_gets_lean_s_own_sign():
    said = r"$\text{lift } m \ x \circ \gamma = f$"
    assert compose.put_right(said, LIFT, "", True) == r"$\text{lift } m \ x \gg \gamma = f$"
    assert compose.put_right("`f i ∘ ι Y = g i`", "`f i ≫ ι Y = g i`", "", True) == "`f i ≫ ι Y = g i`"
    assert compose.put_right(r"$F \circ G$", "`F ⋙ G`", "", True) == r"$F \ggg G$"


@pytest.mark.parametrize("line, said", [
    (LIFT, r"$\gamma \circ \operatorname{lift}(m, x) = f$"),
    (LIFT, r"$\text{lift } m \ x \gg \gamma = f$"),
    (AFTER, r"the weight space $V_{\chi \circ \operatorname{toEndo}}$"),
    (AFTER, r"$(\chi \circ_\ell \ \text{toEndo})$"),
    ("Uses `χ.comp toEndo`.", r"$\chi \circ \text{toEndo}$"),
    ("`f ≫ g = g ≫ f`", r"$g \circ f = f \circ g$"),              # they commute: either order is there
    ("`F.map a ≫ F.map b = c`", r"$F(b) \circ F(a) = c$"),
    ("`f x = y`", r"$(g \circ f)(x)$"),                             # nothing of Lean's to compare with
    ("`e ≫ f = g`", r"a rotation by $90^\circ$ and $s^{\circ}$"),   # not a composition at all
])
def test_a_composition_in_the_right_order_is_left_alone(line, said):
    assert compose.put_right(said, line, "", keep_lean_order=False) == said
    assert compose.problem(said, line, "") == ""


@pytest.mark.parametrize("said", [
    r"$\mathcal C \circ \mathrm f$", r"$\text{a {b} c} \circ \gamma$", r"$\mathcal \circ \text$", r"$\textstyle f \circ g$"])
def test_a_font_command_without_plain_brackets_does_not_break_the_check(said):
    compose.problem(said, LIFT, "")  # one such formula once ended the writing of a whole proof
    compose.put_right(said, LIFT, "", keep_lean_order=False)


def test_a_composition_whose_order_cannot_be_made_out_is_not_let_through():
    assert "does not follow from the lines" in compose.problem(r"$p \circ q = r$", LIFT, "")


def test_followed_by_says_which_comes_first():
    assert "comes first" in compose.problem(r"$\gamma$ followed by $\operatorname{lift}(m, x)$", LIFT, "")
    assert compose.problem(r"$\operatorname{lift}(m, x)$ followed by $\gamma$", LIFT, "") == ""


# --- renamed variables ---------------------------------------------------------------------------

NEW_S = ("Introduces `s : Set X`; adds the known fact `hμs : μ s < ⊤`; the earlier `s` is now shown as `s'`; "
         "the claim becomes `μ.real s ≤ ε`.")
BOTH = ("Introduces `x' : T`; the earlier `x'` is now shown as `x''`; the claim becomes `(F x'').app x' = 0`.")


def test_the_new_variable_told_under_the_old_one_s_new_name():
    said = r"Let $s'$ be a set with $\mu(s') < \infty$. The earlier $s$ is now shown as $s'$. We prove $\mu(s') \le \epsilon$."
    assert names.put_new_names_right(said, NEW_S) == (
        r"Let $s$ be a set with $\mu(s) < \infty$. The earlier $s$ is now shown as $s'$. We prove $\mu(s) \le \epsilon$.")
    assert names.put_new_names_right(r"Let $s^\prime$ be a set.", NEW_S) == r"Let $s$ be a set."


@pytest.mark.parametrize("line, said", [
    (NEW_S, r"Let $s$ be a set with $\mu(s) < \infty$."),
    (NEW_S, r"The set $s$ is new, and the original set is now $s'$."),
    (BOTH, r"The claim becomes $F(x'').\operatorname{app}(x') = 0$."),       # the line uses both
    ("Introduces `t : Set X`; the claim becomes `μ s' ≤ ε`.", r"$\mu(s') \le \epsilon$"),
    (NEW_S, r"We use the derivative $f'$ and $s''$."),
])
def test_names_that_are_right_stay(line, said):
    assert names.put_new_names_right(said, line) == said


def test_the_earlier_variable_told_as_the_one_introduced():
    assert "The line introduces x'" in names.wrong_newcomer(r"The claim is generalized by introducing a variable $x''$ of type $T$.", BOTH)
    assert "The line introduces x'" in names.wrong_newcomer(r"It is applied to $x'$, where $x''$ is introduced.", BOTH)
    for right in (r"The tactic `ext` introduces $x' : T$, replacing the original $x'$ with $x''$.",
                  r"By introducing $x'$, the claim becomes $F(x'')(x') = 0$.",
                  r"We introduce $x'$; the earlier $x'$ is now $x''$."):
        assert names.wrong_newcomer(right, BOTH) == ""


def test_lean_s_mark_on_a_name_with_a_prime_of_its_own_is_shown_as_primes():
    doc = primed_dagger_doc()
    (thm,) = doc.theorems
    line = sheet(thm, thm.root, doc.consts).shown[0]
    assert "✝" not in line and "`add σ' σ'' = σ''`" in line  # and the two stay apart


# --- objects misread -----------------------------------------------------------------------------

def test_a_map_applied_to_something_is_not_a_product():
    assert "applied to univ" in names.misread(r"to show that $0 \cdot \text{univ} = 1$", "To prove: `0 univ = 1`.", "")
    assert names.misread(r"to show that $0(\text{univ}) = 1$", "To prove: `0 univ = 1`.", "") == ""
    assert names.misread(r"$c \cdot \text{vol} = 1$", "To prove: `c * vol = 1`.", "") == ""
    assert names.misread(r"$c \cdot \text{vol} = 1$", "To prove: `c • vol = 1`.", "") == ""


def test_a_bracket_is_not_a_pairing():
    line = "Adds the known fact `hv : ∀ x, ⁅x, v⁆ = χ x • v`."
    assert "none" in names.misread(r"the pairing of $x$ with $v$", line, line)
    assert names.misread(r"the inner product of $x$ and $v$", "`inner ℝ x v = 0`", "`inner ℝ x v = 0`") == ""
    assert names.brackets(r"$\langle x, v \rangle = \chi(x)$", line) == r"$[ x, v ] = \chi(x)$"
    kept = r"$\langle v, h \rangle$ and $\langle x, w \rangle$"
    assert names.brackets(kept, line) == kept
    assert names.brackets(r"$\langle x, v \rangle$", "`inner x v`") == r"$\langle x, v \rangle$"


def test_where_a_map_goes_is_taken_from_the_line():
    line = "Introduces `g : A ⟶ obj I κ f`; adds the known fact `sq : CommSq g i (πObj I κ f) b`."
    assert "into πObj" in names.misread(r"Let $g: A \to \pi\text{Obj}(I, \kappa, f)$ be given.", line, line)
    assert "into πObj" in names.misread(r"for any $f_1: A \to \pi\text{Obj}$", "`∀ {f_1 : A ⟶ obj I κ f}, P f_1 πObj`", "")
    for right in (r"Let $g: A \to \text{obj}(I, \kappa, f)$ be given.", r"Let $g: A \to X_\kappa$ be given.",
                  r"Let $h: A \to \pi\text{Obj}$ be given."):
        assert names.misread(right, line, line) == ""


# --- hypotheses left out -------------------------------------------------------------------------

STATES = ("Given `μ : Measure α`, `inst' : IsProbabilityMeasure μ`, `inst✝ : TrivialStar R`, "
          "`hf : ContinuousOn f (s ∩ closure {a | p a})`, `h0 : 0 < c`. To prove: `P μ`.")
FACTS = {"inst'", "inst✝", "hf", "h0"}


def test_conditions_a_sentence_leaves_out_are_found():
    said = r"Let $\mu$ be a measure and $f$ continuous on the part of $s$ where $p$ holds. We prove $P(\mu)$."
    assert names.unsaid(said, STATES, FACTS) == [
        "IsProbabilityMeasure μ", "TrivialStar R", "ContinuousOn f (s ∩ closure {a | p a})", "0 < c"]
    assert names.unsaid(r"Let $\mu$ be a probability measure, let the star operation of $R$ be trivial, let $f$ be "
                        r"continuous on $s$ within the closure of $\{a \mid p(a)\}$, and let $0 < c$.", STATES, FACTS) == []


# --- all of it in the program --------------------------------------------------------------------

class Model:
    name = "scripted"

    def __init__(self, *answers):
        self.answers = list(answers)

    def complete(self, system, context, turns, schema):
        return self.answers.pop(0)


OK = {"claims": [], "verdict": "supported", "problem": ""}


def test_a_reading_is_put_right_and_completed_as_it_is_written():
    doc = composition_doc()
    (thm,) = doc.theorems
    answer = {"title": "Composing", "items": [
        {"lines": [1], "text": r"Let $f, g, u, v, w$ be maps in a category with $f \circ g = u \circ v$. "
                               r"We prove $f \circ g \circ w = u \circ v \circ w$."},
        {"lines": [2], "text": r"This follows by routine simplification from $f \circ g = u \circ v$."}]}
    reading, findings = explain_subproof(Model(answer, OK, OK), thm, thm.root, "mathematician", doc.consts)
    first, second = reading["items"]
    assert first["text"] == (r"Let $f, g, u, v, w$ be maps in a category with $g \circ f = v \circ u$. "
                             r"We prove $w \circ g \circ f = w \circ v \circ u$. Also assumed, in Lean's words: `HasPushouts C`.")
    assert second["text"].endswith(r"from $g \circ f = v \circ u$.")
    assert not findings

    # Said in the sentence, the condition is not added; and only the theorem's own line gets one.
    sh = sheet(thm, thm.root, doc.consts)
    assert _with_conditions(sh, [1], "Let $C$ be a category with pushouts and $f$, $g$, $u$, $v$ maps.").endswith("maps.")
    assert _with_conditions(sh, [2], "This is routine.") == "This is routine."


def test_a_saved_sentence_that_the_record_contradicts_gives_way_to_lean_s_line():
    doc = composition_doc()
    (thm,) = doc.theorems
    entry = {"findings": [], "subproofs": {thm.id: {"title": "Composing", "mathematician": [
        {"lines": [0], "steps": [thm.id], "text": r"We prove $f \circ g \circ w = u \circ v \circ w$."},
        {"lines": [1], "steps": [thm.id + ".1"], "text": r"This follows from $p \circ q = r$."}]}}}
    new = brought_up_to_date(json.loads(json.dumps(entry)), thm, doc.consts)
    first, second = new["subproofs"][thm.id]["mathematician"]
    assert r"$w \circ g \circ f = w \circ v \circ u$" in first["text"]
    assert second["exact"] and second["text"].startswith("Proves `f ≫ g ≫ w")
    (finding,) = new["findings"]
    assert finding["item"] == 2 and finding["source"] == "rule" and finding["audience"] == "mathematician"
    assert brought_up_to_date(json.loads(json.dumps(new)), thm, doc.consts) == new  # nothing more to do


def test_the_rules_for_a_sentence_include_these():
    doc = composition_doc()
    (thm,) = doc.theorems
    sh = sheet(thm, thm.root, doc.consts)
    found = sentence_problems(sh, "mathematician", {"lines": [2], "text": r"This gives $p \circ q = r$."})
    assert any("composition" in p for p in found)


def test_a_greek_letter_in_code_is_shown_as_the_letter():
    doc = composition_doc()
    (thm,) = doc.theorems
    sh = sheet(thm, thm.root, doc.consts)
    assert _settled(r"The step names `colimit.\iota F` and $\iota$; `s \ t` stays.", sh, [2], "lean_learner") \
        == r"The step names `colimit.ι F` and $\iota$; `s \ t` stays."


def test_a_listed_set_the_lines_do_not_have_is_noticed():
    line = "Case `right.mpr.inl`. Besides what the proof started with: `x : G`, `hx : x = 1`. To prove: `x ∈ {1} ∪ {a}`."
    assert "{1, a}" in names.other_list(r"it remains to show that $x \in \{1, a\}$", line)
    for text, record in ((r"it remains to show that $x \in \{1\} \cup \{a\}$", line),
                         (r"$x \in \{a, 1\}$", "`x ∈ {1, a}`"),                    # in another order
                         (r"$i \in \{x_1, x_{2}\}$", "`i ∈ {x₁, x_2}`".replace("₁", "_1")),
                         (r"$\{x \mid x < 1, x > 0\}$", "`x`"),                    # not a list of elements
                         (r"the set {1, a}", "`x`")):                              # not a formula
        assert names.other_list(text, record) == "", text
