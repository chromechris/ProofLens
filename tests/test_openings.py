"""What is given and what is to be proved, said by fixed code from Lean's own line."""
import json
import re
from pathlib import Path

import pytest

from prooflens.explain import sheet
from prooflens.model import _hidden_kinds, build_document
from prooflens.openings import sentence

FACTS = {"inst✝ : Group G", "inst₀ : Ring R", "inst₁ : Module R N", "inst₂ : AddCommGroup N", "hf : Continuous f",
         "hx : x ∈ Icc 0 1", "h : a ≤ b", "h : ¬a = b", "hT : Tendsto f (𝓝 a) (𝓝 b)", "ho : IsOpen (T% s)",
         "hM : ∀ (i : ι), IsClosed (M i)"}
THINGS = {"G", "R", "N", "x", "y", "f", "a", "b", "n", "ι", "M", "s", "T"}
BELOW = " Below are the tactic steps written inside it, each block with the goal Lean records for it."


def said(line, audience="mathematician"):
    return sentence(line, audience, FACTS, THINGS | {"h", "hf", "hx", "hT", "ho", "hM"}, THINGS)


@pytest.mark.parametrize("line, words", [
    ("Given `G : Type u_1`, `inst✝ : Group G`, `x y : G`, `n : ℕ`. To prove: `x * y = y * x`.",
     r"What is given: $G$ is a group; $x, y \in G$; and $n \in \mathbb{N}$. To prove: $x \cdot y = y \cdot x$."),
    ("Given `R : Type u`, `N : Type v`, `inst₀ : Ring R`, `inst₂ : AddCommGroup N`, `inst₁ : Module R N`. "
     "To prove: `Module.Finite R N`.",
     "What is given: $R$ is a ring; $N$ is an additive commutative group; and $N$ is a module over $R$. "
     "To prove: $N$ is a finitely generated module over $R$."),
    ("Given `f : ℝ → ℝ`, `hf : Continuous f`, `x : ℝ`, `hx : x ∈ Icc 0 1`. To prove: `f x = 0`.",
     r"What is given: $f : \mathbb{R} \to \mathbb{R}$; $f$ is continuous; $x \in \mathbb{R}$; and $x \in [0, 1]$. "
     r"To prove: $f(x) = 0$."),
    ("Given `f : ℝ → ℝ`, `a b : ℝ`, `hT : Tendsto f (𝓝 a) (𝓝 b)`. To prove: `f a = b`.",
     r"What is given: $f : \mathbb{R} \to \mathbb{R}$; $a, b \in \mathbb{R}$; and $f$ tends to $b$ as its argument tends to $a$. "
     r"To prove: $f(a) = b$."),
    # What cannot be read stays as Lean wrote it, and the rest is said all the same.
    ("Given `ι : Type`, `M : ι → Type u_2`, `s : Set ι`, `ho : IsOpen (T% s)`. To prove: `IsClosed s`.",
     r"What is given: $\iota$ is a set; $M$ is a family of sets, one for each element of $\iota$; $s$ is a subset of $\iota$; "
     r"and `IsOpen (T% s)`. To prove: $s$ is closed."),
    ("Besides what the proof started with: `h : a ≤ b`. No longer available: `h : ¬a = b`. To prove: `a < b`.",
     r"Known here, besides what the proof started with: $a \le b$. No longer available: $a \ne b$. To prove: $a < b$."),
    ("This step as a whole adds the known fact `h : a ≤ b`; the claim is unchanged." + BELOW,
     r"This part adds the known fact that $a \le b$. The claim is unchanged. Its steps are set out below."),
    ("This step as a whole replaces the claim `a = b` by `a ≤ b` (a backward step: nothing new is known yet, it now "
     "suffices to prove the new claim)." + BELOW,
     r"This part replaces the claim $a = b$ by $a \le b$, which it now suffices to prove. Its steps are set out below."),
    ("This step as a whole splits this into 2 goals, each to be proved separately: (1) the goal labelled mp: adds the known "
     "fact `h : a ≤ b`; the claim becomes `a < b`; (2) the goal labelled mpr: replaces the claim `a = b` by `a ≤ b`." + BELOW,
     r"This part splits the goal into 2 goals, each to be proved separately: (1) adds the known fact $a \le b$; the claim "
     r"becomes $a < b$; (2) replaces the claim $a = b$ by $a \le b$. Its steps are set out below."),
])
def test_a_line_about_a_goal_in_words(line, words):
    assert said(line) == words
    assert said(line, "undergraduate") == words


def test_a_reader_of_lean_is_shown_lean_and_the_names_of_the_facts():
    line = "Given `G : Type u_1`, `inst✝ : Group G`, `x y : G`, `hx : x ∈ Icc 0 1`. To prove: `x * y = y * x`."
    assert said(line, "lean_learner") == \
        "Given `G : Type u_1`, `[Group G]`, `x y : G`, `hx : x ∈ Icc 0 1`. The goal is `x * y = y * x`."


def test_nothing_given_is_left_out():
    given = ["G : Type u_1", "inst✝ : Group G", "R : Type u", "inst₀ : Ring R", "f : ℝ → ℝ", "hf : Continuous f", "x y : G",
             "n : ℕ", "s : Set ℝ", "ho : IsOpen (T% s)", "a b : ℝ", "h : a ≤ b", "hM : ∀ (i : ι), IsClosed (M i)"]
    whole = "Given " + ", ".join(f"`{g}`" for g in given) + ". To prove: `a = b`."
    everything = said(whole)
    for one in given:
        if one.endswith("Type u_1") or one.endswith("Type u"):
            continue  # a bare set, which the structure on it already names
        alone = said(f"Given `{one}`. To prove: `a = b`.")
        words = re.fullmatch(r"What is given: (.*)\. To prove: \$a = b\$\.", alone)[1]
        assert words in everything, one


def test_a_line_of_an_unknown_form_still_loses_nothing():
    line = "Something new about `a ≤ b` that no rule here knows."
    assert "a \\le b" in said(line) and "Something new about" in said(line)


def test_what_a_set_was_defined_as_is_said():
    line = "Given `R : Type u`, `inst₀ : Ring R`, `N : Type v := FractionRing R`. To prove: `a = b`."
    assert r"$N$ is a set, namely $\operatorname{FractionRing}(R)$" in said(line)


@pytest.mark.parametrize("kind, words", [
    ("Type u → Type u", "$F$ is an assignment of a set to each set"),
    ("Type u → Type (max u v)", "$F$ is an assignment of a set to each set"),
    ("Type u → Prop", "$F$ is a property of sets"),
    # No words that are right for all of these: as Lean has it.
    ("Type u → Sort v", "`F : Type u → Sort v`"),
    ("Sort u → Prop", "`F : Sort u → Prop`"),
    ("Type u → Type u → Type u", "`F : Type u → Type u → Type u`"),
    ("(Type u → Type u) → Type u", "`F : (Type u → Type u) → Type u`"),
    # Sets they are.
    ("Type", "$F$ is a set"), ("Sort u_1", "$F$ is a set"), ("Type (max (u + 1) v)", "$F$ is a set"), ("Type ?u.15", "$F$ is a set"),
])
def test_what_is_made_from_types_is_no_set(kind, words):
    """`t : Type u → Type u` was told as "t is a set"."""
    assert said(f"Given `F : {kind}`. To prove: `a = b`.") == f"What is given: {words}. To prove: $a = b$."
    assert said(f"Given `F : {kind}`. To prove: `a = b`.", "lean_learner") == f"Given `F : {kind}`. The goal is `a = b`."


def test_two_assignments_are_told_together():
    assert said("Given `S T : Type u → Type u`, `G : Type u`, `P Q : Type u → Prop`. To prove: `a = b`.") == (
        "What is given: $S$ and $T$ are assignments of a set to each set; $G$ is a set; and $P$ and $Q$ are properties of sets. "
        "To prove: $a = b$.")


def test_the_words_for_a_structure_bring_no_letters_of_their_own():
    from prooflens.words import BEHIND as _BEHIND, BY_KIND, BY_SECOND, SAID as _SAID
    for name, words in {**_SAID, **_BEHIND, **BY_KIND, **BY_SECOND}.items():
        for formula in re.findall(r"\$([^$]*)\$", words if isinstance(words, str) else " ".join(words)):
            assert not re.search(r"(?<![\\A-Za-z{])[a-zA-Z](?![A-Za-z])", re.sub(r"\{\d\}", "", formula)), name


def test_a_name_used_again_for_another_thing():
    line = "Besides what the proof started with: `n : ℕ`, `h : a ≤ b`. No longer available: `n : ℝ`. To prove: `a = b`."
    assert said(line) == (r"Known here, besides what the proof started with: $n \in \mathbb{N}$; and $a \le b$. The $n$ here is new; "
                          r"it is not the earlier $n$. No longer available, where $n$ still means the earlier one: $n \in \mathbb{R}$. "
                          r"To prove: $a = b$.")


def test_the_new_name_of_a_fact_is_not_told():
    line = "This step as a whole adds the known fact `h : a ≤ b`; the earlier `h` is now shown as `h'`; the claim is unchanged." + BELOW
    assert said(line) == r"This part adds the known fact that $a \le b$. The claim is unchanged. Its steps are set out below."


@pytest.mark.parametrize("goal, words", [
    # What a "not" reaches must be seen: here it is the first half only.
    ("¬M.Indep I ↔ M.Dep I", "“it is not true that $I$ is independent in $M$” if and only if $I$ is dependent in $M$"),
    ("∀ (a b : α), ¬G.Adj a b → IsUnit a → IsUnit b",
     "for all $a, b \\in \\alpha$, if it is not true that $a$ and $b$ are adjacent in $G$ and if $a$ is a unit, then $b$ is a unit"),
    ("¬s.Nonempty", "$s$ is empty"),
    ("∃ x ∈ s, IsUnit x", "there is $x \\in s$ such that $x$ is a unit"),
    # The two sides differ in Lean and not in words: Lean's text it is.
    ("Even ↑n ↔ Even n", "`Even ↑n ↔ Even n`"),
])
def test_a_claim_in_words(goal, words):
    assert said(f"Given `n : ℕ`, `s : Set α`, `G : SimpleGraph α`, `M : Matroid α`, `I : Set α`. To prove: `{goal}`.").endswith(
        f"To prove: {words}.")


@pytest.mark.parametrize("entry, words", [
    ("x : Q.Ring", r"$x \in \operatorname{Ring}(Q)$"),  # an element of the ring of Q; Q itself is no ring
    ("T : Monad C", "`T : Monad C`"),  # a monad on C, which itself is no monad
    ("e : (α : Type u) → t α ≃ s α", r"$e$ gives, for every set $\alpha$, an element of $t(\alpha) \overset{\text{bij.}}{\simeq} s(\alpha)$"),
])
def test_what_is_a_thing_is_not_told_as_a_condition(entry, words):
    names = THINGS | {"Q", "C", "e", "t"}
    assert sentence(f"Given `{entry}`. To prove: `a = b`.", "mathematician", FACTS, names, names) == \
        f"What is given: {words}. To prove: $a = b$."


def test_a_condition_made_from_a_property_that_is_given():
    line = "Given `p : ι → Prop`, `K : ι → Set α`. To prove: `x ∈ ⋃ i, ⋃ (_ : p i), K i`."
    assert said(line).endswith(r"To prove: $x \in \bigcup_{i,\ p(i)} K(i)$.")


def told(kinds, claim):
    names = {n for k in kinds for n in k.partition(" : ")[0].split()}
    return sentence(f"To prove: `{claim}`.", "mathematician", set(), names, names, set(kinds)).removeprefix("To prove: ")


@pytest.mark.parametrize("kinds, claim, words", [
    # Mathlib means left ideals; for a commutative ring there is no other kind.
    (["R : Type", "inst : Ring R"], "IsNoetherianRing R", "$R$ is left Noetherian."),
    (["R : Type", "inst : CommRing R"], "IsNoetherianRing R", "$R$ is Noetherian."),
    (["R : Type", "inst : Ring R"], "IsPrincipalIdealRing R", "every left ideal of $R$ is principal."),
    (["p q : R"], "IsCoprime p q", "some multiple of $p$ and some multiple of $q$ add up to 1."),
    (["p q : ℤ"], "IsCoprime p q", "$p$ and $q$ are coprime."),
    (["p q : Ideal R"], "IsCoprime p q", "the ideals $p$ and $q$ add up to the whole ring."),
    (["p q : Subring R"], "Disjoint p q", "the intersection of $p$ and $q$ is as small as it can be: the least subring."),
    (["p : Submodule R M", "q : Submodule R M"], "Disjoint p q", "$p$ and $q$ intersect only trivially."),
    (["p q : Set M"], "Disjoint p q", "$p$ and $q$ are disjoint."),
    (["G : Digraph V", "a b : V"], "G.Adj a b", "there is an edge from $a$ to $b$ in $G$."),
    (["K : Type", "E : Type", "inst : SeminormedAddCommGroup E"], "IsPGroup p G", "the order of every element of $G$ divides a power of $p$."),
])
def test_the_words_fit_what_they_are_said_of(kinds, claim, words):
    assert told(kinds, claim) == words


def test_an_ideal_of_a_ring_that_need_not_commute_is_a_left_ideal():
    for kind, words in (("Ring", "a left ideal"), ("CommRing", "an ideal"), ("Field", "an ideal")):
        said = sentence(f"Given `R : Type`, `inst : {kind} R`, `I : Ideal R`. To prove: `I = I`.", "mathematician",
                        set(), {"R", "I"}, {"R", "I"}, {f"inst : {kind} R", "R : Type", "I : Ideal R"})
        assert f"$I$ is {words} of $R$" in said


def test_a_letter_with_two_types_is_not_guessed_at():
    kinds, names = {"l : ℝ", "l : Filter α", "s : Set ℝ"}, {"l", "s"}
    said = lambda line: sentence(line, "mathematician", set(), names, names, kinds)  # noqa: E731
    assert said("To prove: `Ioi l ⊆ s`.") == "To prove: `Ioi l ⊆ s`."  # what l is here is not known
    assert r"$(l, \infty) \subseteq s$" in said("Given `l : ℝ`. To prove: `Ioi l ⊆ s`.")  # the line says it


def of_kinds(name):
    """The first line of a proof of Kinds.lean, for a reader of formulas."""
    folder = Path(__file__).resolve().parent / "fixtures"
    document = build_document(json.loads((folder / "Kinds.trace.json").read_text(encoding="utf-8")),
                              (folder / "Kinds.lean").read_text(encoding="utf-8"))
    theorem = next(t for t in document.theorems if t.name == name)
    sh = sheet(theorem, next(iter(theorem.subproofs())), document.consts)
    return sentence(sh.shown[0], "mathematician", sh.stated, sh.around, sh.things, sh.kinds, sh.over)


def test_an_equation_in_other_numbers_says_so():
    """`3 ^ 2 = -1` is true modulo 5 and never of ordinary numbers; Lean prints it without a word."""
    said = of_kinds("hidden_number")
    assert said.endswith(r"$3 \cdot 3 = 4$ and $3^{2} = -1$ are statements about elements of $\{0, \ldots, 4\}$, "
                         r"whose sums and products are taken modulo $5$, not about ordinary numbers.")
    assert "2 + 2 = 4$" not in said.partition("Notation:")[2]  # whole numbers: nothing hidden
    trap = "hidden\t3 ^ m = -1\tZMod (2 * k + 1)"
    assert " ".join(_hidden_kinds([trap])) == \
        "`3 ^ m = -1` is a statement about elements of `ZMod (2 * k + 1)`, the integers modulo `2 * k + 1`, not about ordinary numbers."


@pytest.mark.parametrize("name, words", [
    ("ranges", r"$\exists m \in \mathbb{N}, k \in \mathbb{Z},\ m = n \land k = 0$"),
    # the second range depends on the first: Lean's record leaves it empty, and "n, i ∈ X" would say it of both
    ("dependent", r"$\exists n, i,\ i = n$"),
])
def test_what_there_is_ranges_over_something(name, words):
    assert words in of_kinds(name)


def test_a_range_is_said_of_all_the_letters_or_of_none():
    line = lambda over: sentence("To prove: `∃ U, a ∈ U ∧ ∃ n y, y ∈ U n`.", "mathematician", set(), set(), set(), set(), over)  # noqa: E731
    assert r"\exists U : \operatorname{Clopens}(X),\ a \in U \land (\exists n, y,\ y" in line({"U": "Clopens X", "y": "F"})
    assert r"\exists n \in \mathbb{N}, y \in F,\ y" in line({"n": "ℕ", "y": "F"})


def test_an_ideal_that_is_a_unit_elsewhere_is_no_unit_of_the_ideals():
    kinds = {"R : Type", "inst : CommRing R", "I : Ideal R"}
    names = {"R", "I"}
    said = sentence("Given `hI : IsUnit ↑I`. To prove: `I = I`.", "mathematician", {"hI : IsUnit ↑I"}, names, names, kinds)
    assert "`IsUnit ↑I`" in said and "is a unit" not in said
