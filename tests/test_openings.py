"""What is given and what is to be proved, said by fixed code from Lean's own line."""
import json
import re
from pathlib import Path

import pytest

from prooflens.explain import _ranges, sheet
from prooflens.model import _hidden_kinds, _notes, build_document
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
     r"This part splits the goal into 2 goals, each to be proved separately: (1) Known: $a \le b$; to prove: $a < b$. "
     r"(2) To prove: $a \le b$. Its steps are set out below."),
    # Two forms of Lean's that are one on paper: it is said what Lean tells apart, and nothing seems to go in a circle.
    ("This step as a whole replaces the claim `¬a = b` by `a ≠ b` (a backward step: nothing new is known yet, it now "
     "suffices to prove the new claim)." + BELOW,
     r"This part replaces the claim $a \ne b$ by one that reads the same here, which it now suffices to prove. Lean tells them "
     r"apart as `¬a = b` and `a ≠ b`. Its steps are set out below."),
    ("This step as a whole changes the type of `x` from `N ⊕ N` to `N`; the claim is unchanged." + BELOW,
     r"Instead of $x \in (N \amalg N)$ there is now $x \in N$. The claim is unchanged. Its steps are set out below."),
    # Which fact the steps inside work on, for a reader who is not told the names of facts.
    ("This step as a whole changes the known fact `h` from `a ≤ b` to `a < b`; the claim is unchanged. Below are the steps "
     "written inside it. They rewrite a part of the known fact `h`: what they work on is an expression in focus, not a claim.",
     r"This part replaces the known fact $a \le b$ by $a < b$. The claim is unchanged. Its steps are set out below. They rewrite "
     "a part of that known fact: what they work on is an expression in focus, not a claim."),
    ("This step as a whole adds the known fact `h : a ≤ b`; the claim is unchanged. Below are the steps written inside it. "
     "They rewrite a part of the known fact `hf`: what they work on is an expression in focus, not a claim.",
     r"This part adds the known fact that $a \le b$. The claim is unchanged. Its steps are set out below. They rewrite "
     "a part of a known fact: what they work on is an expression in focus, not a claim."),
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
    ("e : (α : Type u) → t α ≃ s α", r"$e$ gives, for every set $\alpha$, a bijection from $t(\alpha)$ to $s(\alpha)$"),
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


TRIVIALLY, SETS = "{} and {} intersect only trivially.", "{} and {} are disjoint."


@pytest.mark.parametrize("kinds, claim, words", [
    # `Disjoint` says that nothing but the least lies below both. For two subspaces that is {0}. For an ideal and a
    # multiplicative set as sets, `↑I` and `↑S`, it is the empty set: "only trivially" would be false of them.
    (["I : Ideal R", "S : Submonoid R"], "Disjoint ↑I ↑S", SETS.format("$I$", "$S$")),
    (["I : Ideal R", "r : R"], "Disjoint ↑I ↑(Submonoid.powers r)", SETS.format("$I$", r"$\operatorname{Submonoid.powers}(r)$")),
    (["K : Subgroup G", "s : Set G"], "Disjoint s ↑K", SETS.format("$s$", "$K$")),
    # A Lie submodule with the arrow is the subspace it is, unless a set stands beside it.
    (["N P : LieSubmodule R L M"], "Disjoint ↑N ↑P", TRIVIALLY.format("$N$", "$P$")),
    (["N : LieSubmodule R L M", "s : Set M"], "Disjoint ↑N s", SETS.format("$N$", "$s$")),
    # Whichever of the two tells what they are.
    (["P : Subgroup G"], "Disjoint ⊤ P", TRIVIALLY.format(r"$\top$", "$P$")),
    (["p : ι → Submodule R M", "i j : ι"], "Disjoint (p i) (p j)", TRIVIALLY.format("$p(i)$", "$p(j)$")),
    (["X Y : ι → Set G", "i j : ι"], "Disjoint (X i) (Y j)", SETS.format("$X(i)$", "$Y(j)$")),
    # Functions of Mathlib whose values are subspaces.
    (["χ ψ : L → R"], "Disjoint (genWeightSpace M χ) (genWeightSpace M ψ)", TRIVIALLY.format(
        r"$\operatorname{genWeightSpace}(M, \chi)$", r"$\operatorname{genWeightSpace}(M, \psi)$")),
    (["f : Module.End K V", "a b : K"], "Disjoint (f.eigenspace a) (f.eigenspace b)", TRIVIALLY.format(
        r"$\operatorname{eigenspace}(f, a)$", r"$\operatorname{eigenspace}(f, b)$")),
    (["s t : Set α"], "Disjoint (supported M R s) (supported M R t)", TRIVIALLY.format(
        r"$\operatorname{supported}(M, R, s)$", r"$\operatorname{supported}(M, R, t)$")),
    (["f : M →ₗ[R] N", "g : L →ₗ[R] M"], "Disjoint f.ker g.range", TRIVIALLY.format(r"$\operatorname{ker}(f)$", r"$\operatorname{range}(g)$")),
    # The kernel of a filter is a set; the range of a ring homomorphism has more in it than 0; of `(f - 1).ker` alone nothing is known.
    (["f : Filter α", "s : Set α"], "Disjoint f.ker s", SETS.format(r"$\operatorname{ker}(f)$", "$s$")),
    (["f : A →+* B", "g : C →+* B"], "Disjoint f.range g.range",
     r"the intersection of $\operatorname{range}(f)$ and $\operatorname{range}(g)$ is as small as it can be."),
    (["f : M →ₗ[R] M"], "Disjoint (f - 1).ker (f - 1).range",
     r"the intersection of $\operatorname{ker}(f - 1)$ and $\operatorname{range}(f - 1)$ is as small as it can be."),
    (["f : M →ₗ[R] M", "p : Submodule R M"], "Disjoint (f - 1).ker p", TRIVIALLY.format(r"$\operatorname{ker}(f - 1)$", "$p$")),
    (["G H : SimpleGraph V"], "Disjoint G H", "$G$ and $H$ have no edge in common."),
    (["p : ι → Submodule R M"], "Pairwise (Disjoint on p)", "the members of the family $p$ pairwise intersect only trivially."),
    (["X : ι → Set G"], "Pairwise (Disjoint on X)", "the members of the family $X$ are pairwise disjoint."),
    (["s : Set ι", "p : ι → Submodule R M"], "s.PairwiseDisjoint p",
     "the members of the family $p$ with index in $s$ pairwise intersect only trivially."),
    (["s : Set ι", "X : ι → Set G"], "s.PairwiseDisjoint fun i => X i",
     r"the members of the family $i \mapsto X(i)$ with index in $s$ are pairwise disjoint."),
])
def test_disjoint_things_are_said_to_share_nothing_only_where_they_do(kinds, claim, words):
    assert told(kinds, claim) == words


@pytest.mark.parametrize("kinds, claim, words", [
    (["A : Matrix n n ℝ"], "Pairwise fun i j => A i j < 0", r"$A(i, j) < 0$ for all $i \ne j$."),
    (["s : Set ι", "f : ι → G"], "s.Pairwise fun i j => Commute (f i) (f j)", r"$f(i)$ and $f(j)$ commute for all $i \ne j$ in $s$."),
    (["s : Finset ι", "f : ι → ℕ"], "(↑s).Pairwise fun i j => f i ≠ f j", r"$f(i) \ne f(j)$ for all $i \ne j$ in $s$."),
    (["s : Set ι", "f : ι → ℕ"], "Set.Pairwise s fun i => fun j => f i ≠ f j", r"$f(i) \ne f(j)$ for all $i \ne j$ in $s$."),
    # A letter that is the name of the set as well gives way to another one.
    (["s : Set ι", "f : ι → ℕ"], "s.Pairwise fun s j => f s ≠ f j", r"$f(p) \ne f(j)$ for all $p \ne j$ in $s$."),
    # What has no plain end by itself is written out.
    (["f : ι → ℕ"], "Pairwise fun i j => i < j → f i < f j", r"$\forall i, j,\ i \ne j \to (i < j \to f(i) < f(j))$."),
    (["P : ℕ → Subgroup G"], "Pairwise fun p q => ∀ (x y : G), x ∈ P p → y ∈ P q → Commute x y",
     r"for all $p, q$, if $p \ne q$, then for all $x, y \in G$, if $x \in P(p)$ and $y \in P(q)$, then $x$ and $y$ commute."),
    # "Some multiple of f(i) ... for all i ≠ j" could be taken for one that does for all of them.
    (["f : ι → R"], "Pairwise fun i j => IsCoprime (f i) (f j)",
     r"for all $i, j$, if $i \ne j$, then some multiple of $f(i)$ and some multiple of $f(j)$ add up to 1."),
    (["A : Matrix n n ℝ"], "(Pairwise fun i j => A i j < 0) → A.det ≠ 0", r"if $A(i, j) < 0$ for all $i \ne j$, then $\operatorname{det}(A) \ne 0$."),
    (["f : ι → ℕ"], "¬Pairwise fun i j => f i ≠ f j", r"$\neg (\forall i, j,\ i \ne j \to f(i) \ne f(j))$."),
    # A relation that is not written out has to be named.
    (["r : ι → ι → Prop"], "Pairwise r", "any two different things are related by $r$."),
    (["s : Set ι", "r : ι → ι → Prop"], "s.Pairwise r", "any two different elements of $s$ are related by $r$."),
    # Of a list it means those that stand one behind the other.
    (["l : List ℕ"], "List.Pairwise (fun a b => a < b) l", r"$\operatorname{List.Pairwise}({<}, l)$."),
])
def test_what_holds_of_any_two_different_things_is_said_of_them(kinds, claim, words):
    """Not "any two different things are related by i ↦ (j ↦ A(i, j) < 0)"."""
    assert told(kinds, claim) == words


def test_the_function_0_is_not_left_to_be_read_as_a_factor():
    note = " Here the $0$ in front of a bracket is a function, not a factor."
    assert told(["f : ℕ → ℝ", "a b : ℕ"], "0 (2 * a) + 2 * 0 b = f a") == r"$0(2 \cdot a) + 2 \cdot 0(b) = f(a)$." + note
    for claim in ("f 0 (a + 1) = 0", "10 * (a + b) = 0", "x₀ (a + b) = 0", "a ^ 0 * (a + b) = 0"):
        assert "function" not in told(["f : ℕ → ℕ → ℝ", "a b : ℕ", "x₀ : ℕ → ℕ"], claim)
    # Any other number as a function is left as Lean has it: 1 may be the identity, or 1 everywhere.
    for claim in ("(2 : R → R) x = 0", "(1 : R → R) x = 0", "⇑3 x = 0"):
        assert told(["x : R"], claim) == f"`{claim}`."


def test_a_fact_that_reads_the_same_as_one_that_is_known_is_not_said_to_be_gone():
    # `exact_mod_cast` leaves `h : 0 < n` of numbers where `h : 0 < ↑n` was: no reader of formulas can tell them apart.
    facts = {"h : 0 < n", "h : 0 < ↑n", "hm : 0 < m"}
    line = "New here: `h : 0 < n`. No longer available: `h : 0 < ↑n`{}. To prove: `n ≠ 0`."
    say = lambda more: sentence(line.format(more), "mathematician", facts, {"h", "hm", "n", "m"}, {"n", "m"}, {"n m : ℕ"})
    assert say("") == r"New here: $0 < n$. To prove: $n \ne 0$."
    assert say(", `hm : 0 < m`") == r"New here: $0 < n$. No longer available: $0 < m$. To prove: $n \ne 0$."


def test_two_facts_that_read_the_same_are_not_silently_one():
    # `↑p ≠ 0` in a field says that its characteristic does not divide p: more than `p ≠ 0`.
    facts = {"hp : p ≠ 0", "chp : ↑p ≠ 0", "hq : q ≠ 0", "chq : ↑q ≠ 0", "h : 0 < p"}
    say = lambda line: sentence(line, "mathematician", facts, {"k", "p", "q"}, {"k", "p", "q"}, {"k : Type u", "p q : ℕ"} | facts)
    assert say("Given `p q : ℕ`, `hp : p ≠ 0`, `h : 0 < p`, `chp : ↑p ≠ 0`. To prove: `q = q`. Notation: `↑p ≠ 0` is a "
               "statement about elements of `k`, not about ordinary numbers.") == (
        r"What is given: $p, q \in \mathbb{N}$; $p \ne 0$; and $0 < p$. Facts that read the same are told as one here; Lean has them "
        r"as `p ≠ 0` and `↑p ≠ 0`. To prove: $q = q$. Notation: `↑p ≠ 0` is a statement about elements of $k$, not about ordinary numbers.")
    assert ("told as one here; Lean has them as `p ≠ 0` and `↑p ≠ 0`; `q ≠ 0` and `↑q ≠ 0`. To prove"
            in say("Given `p q : ℕ`, `hp : p ≠ 0`, `chp : ↑p ≠ 0`, `hq : q ≠ 0`, `chq : ↑q ≠ 0`. To prove: `q = q`."))
    # `Fact P` is P handed over in another way, and the same fact twice is one fact.
    facts |= {"i : Fact (Nat.Prime p)", "h' : Nat.Prime p", "h'' : 0 < p"}
    assert "told as one" not in say("Given `p : ℕ`, `i : Fact (Nat.Prime p)`, `h' : Nat.Prime p`, `h : 0 < p`, `h'' : 0 < p`. To prove: `q = q`.")


def test_of_two_structures_of_one_kind_only_one_is_gone():
    # In a proof that two lattices with one order are the same, `cases A` leaves B: α is a lattice as before.
    kinds = {"α : Type u", "A B : Lattice α", "x : α"}
    say = lambda line: sentence(line, "mathematician", set(), {"α", "A", "B", "x"}, {"α", "A", "B", "x"}, kinds)
    assert say("New here: `x : α`. No longer available: `A : Lattice α`. To prove: `x = x`.") == (
        r"New here: $x \in \alpha$. No longer available: $A$, one of the structures by which $\alpha$ is a lattice. To prove: $x = x$.")
    assert say("New here: `x : α`. No longer available: `A B : Lattice α`. To prove: `x = x`.") == (
        r"New here: $x \in \alpha$. No longer available: $\alpha$ is a lattice. To prove: $x = x$.")  # both: nothing is left of it
    kinds.remove("A B : Lattice α"); kinds.add("A : Lattice α")
    assert say("New here: `x : α`. No longer available: `A : Lattice α`. To prove: `x = x`.") == (
        r"New here: $x \in \alpha$. No longer available: $\alpha$ is a lattice. To prove: $x = x$.")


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


def test_a_letter_ranges_over_what_lean_recorded_of_the_very_formula():
    # In one part of a proof `∃ a` may speak of a whole number, and in another formula of an element of the group.
    over = _ranges([("∃ a, g ^ a = x", ["over\ta\tℤ"]), ("∃ a, a * x = g", ["over\ta\tG"]), ("∃ n, g ^ n = 1", ["over\tn\tℕ"])], str)
    assert over == {"n": "ℕ", "∃ a, g ^ a = x": {"a": "ℤ"}, "∃ a, a * x = g": {"a": "G"}}
    names, kinds = {"G", "g", "x", "h"}, {"G : Type", "g x : G", "inst : Group G"}
    said = sentence("Given `G : Type`, `g x : G`, `h : ∃ a, a * x = g`. To prove: `∃ a, g ^ a = x`.", "mathematician",
                    {"h : ∃ a, a * x = g"}, names, names, kinds, over)
    assert r"$\exists a \in G,\ a \cdot x = g$" in said
    assert r"To prove: $\exists a \in \mathbb{Z},\ g^{a} = x$" in said
    assert r"$\exists a,\ a = x$" in sentence("To prove: `∃ a, a = x`.", "mathematician", set(), names, names, kinds, over)  # of this one nothing is recorded


def test_a_range_is_said_of_all_the_letters_or_of_none():
    line = lambda over: sentence("To prove: `∃ U, a ∈ U ∧ ∃ n y, y ∈ U n`.", "mathematician", set(), set(), set(), set(), over)  # noqa: E731
    assert r"\exists U : \operatorname{Clopens}(X),\ a \in U \land (\exists n, y,\ y" in line({"U": "Clopens X", "y": "F"})
    assert r"\exists n \in \mathbb{N}, y \in F,\ y" in line({"n": "ℕ", "y": "F"})


def test_an_ideal_that_is_a_unit_elsewhere_is_no_unit_of_the_ideals():
    kinds = {"R : Type", "inst : CommRing R", "I : Ideal R"}
    names = {"R", "I"}
    said = sentence("Given `hI : IsUnit ↑I`. To prove: `I = I`.", "mathematician", {"hI : IsUnit ↑I"}, names, names, kinds)
    assert "`IsUnit ↑I`" in said and "is a unit" not in said


def given(line, *facts):
    """The sentence for a line, with everything in it but these facts as variables."""
    names = {n for entry in re.findall(r"`([^`]+?) : ", line) for n in entry.split()}
    return sentence(line, "mathematician", set(facts), names, {n for n in names if not any(f.startswith(n + " :") for f in facts)})


SPACE = "Given `X : Type u`, `inst✝² : TopologicalSpace X`, "


@pytest.mark.parametrize("line, facts, words", [
    # Lean names the topology of X, and X has one only: then it is the one that everyone means.
    (SPACE + "`s : Set X`, `hs : IsOpen[inst✝²] s`. To prove: `IsClosed s`.", ["hs : IsOpen[inst✝²] s"],
     "What is given: $X$ is a topological space; $s$ is a subset of $X$; and $s$ is open. To prove: $s$ is closed."),
    (SPACE + "`Y : Type v`, `inst✝¹ : TopologicalSpace Y`, `f : X → Y`. To prove: `Continuous[_, inst✝¹] f`.", [],
     r"What is given: $X$ and $Y$ are topological spaces; and $f : X \to Y$. To prove: $f$ is continuous."),
    ("Given `X : Type u`, `inst✝ : MetricSpace X`, `s : Set X`. "
     "To prove: `IsOpen[inst✝.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace] s`.", [],
     "What is given: $X$ is a metric space; and $s$ is a subset of $X$. To prove: $s$ is open."),
    # Of two, one is not to be taken for the other.
    (SPACE + "`t : TopologicalSpace X`, `s : Set X`, `hs : IsOpen[inst✝²] s`. To prove: `IsOpen[t] s`.", ["hs : IsOpen[inst✝²] s"],
     "What is given: $X$ is a topological space; $X$ is a topological space (this is written $t$); $s$ is a subset of $X$; and "
     "`IsOpen[inst✝²] s`. To prove: `IsOpen[t] s`."),
    # The real numbers have one already.
    ("Given `s : Set ℝ`, `t : TopologicalSpace ℝ`. To prove: `IsOpen[t] s`.", [],
     r"What is given: $s$ is a subset of $\mathbb{R}$; and $\mathbb{R}$ is a topological space (this is written $t$). To prove: `IsOpen[t] s`."),
    (SPACE + "`Y : Type v`, `f : X → Y`, `s : Set Y`. To prove: `IsOpen[TopologicalSpace.coinduced f inst✝²] s`.", [],
     r"What is given: $X$ is a topological space; $Y$ is a set; $f : X \to Y$; and $s$ is a subset of $Y$. "
     "To prove: `IsOpen[TopologicalSpace.coinduced f inst✝²] s`."),
])
def test_a_topology_is_left_out_only_where_there_is_no_other(line, facts, words):
    assert given(line, *facts) == words


@pytest.mark.parametrize("line, claim", [
    ("Given `α : Type u`, `s : Set α`. To prove: `s = univ`.", r"$s = \alpha$"),
    ("Given `α : Type u`, `x : α`. To prove: `x ∈ Set.univ`.", r"$x \in \alpha$"),
    # Of the sets in F the whole one is α itself, and not all the subsets of α.
    ("Given `α : Type u`, `F : Set (Set α)`. To prove: `univ ∈ F`.", r"$\alpha \in F$"),
    ("Given `α : Type u`. To prove: `∀ (S : Set (Set α)), Set.univ ∈ S`.", r"$\forall S \subseteq \operatorname{Set}(\alpha),\ \alpha \in S$"),
    ("Given `α : Type u`, `l : Filter α`. To prove: `univ ∈ l`.", r"$\alpha \in l$"),
    ("Given `α : Type u`, `β : Type v`, `f : α → β`. To prove: `f ⁻¹' univ = univ`.", r"$f^{-1}(\beta) = \alpha$"),
    ("Given `α : Type u`, `β : Type v`, `f : α → β`, `t : Set β`. To prove: `f '' univ = t`.", r"$f(\alpha) = t$"),
    ("Given `α : Type u`, `β : Type v`, `f : α → β`. To prove: `InjOn f univ`.", r"$f$ is injective on $\alpha$"),
    ("Given `Ω : Type u`, `m0 : MeasurableSpace Ω`, `μ : Measure Ω`. To prove: `μ univ = 1`.", r"$\mu(\Omega) = 1$"),
])
def test_the_whole_space_is_called_by_its_name(line, claim):
    assert given(line).endswith(f"To prove: {claim}.")


@pytest.mark.parametrize("claim, words", [
    ("univ.Nonempty", r"$\operatorname{univ}$ is not empty"), ("G univ = 1", r"$G(\operatorname{univ}) = 1$")])
def test_where_lean_does_not_say_which_space_is_meant_the_reader_is_told_so(claim, words):
    assert given(f"To prove: `{claim}`.") == \
        f"To prove: {words}. Here $\\operatorname{{univ}}$ stands for a whole set or space, which Lean's line does not name."


@pytest.mark.parametrize("line", [
    "Given `R : Type u`, `inst✝ : CommRing R`, `n : Type v`. To prove: `(univ R n).Monic`.",  # the characteristic polynomial of all matrices
    "Given `c : Cardinal.{u}`. To prove: `lift.{u + 1, u} c < univ.{u, u + 1}`."])  # the number of all ordinals below a universe
def test_other_things_called_univ_are_no_whole_set(line):
    assert r"\operatorname{univ}" in given(line) and "whole set" not in given(line)


def test_a_function_with_a_value_only_under_a_condition():
    line = "Given `α : Type u`, `β : Type v`, `s : Set α`, `f : (a : α) → a ∈ s → β`. To prove: `s = ∅`."
    assert given(line) == (r"What is given: $\alpha$ and $\beta$ are sets; $s$ is a subset of $\alpha$; and $f$ gives, for all $a \in \alpha$, "
                           r"if $a \in s$, an element of $\beta$. To prove: $s = \emptyset$.")


def test_a_letter_that_the_formula_brings_in_itself_is_no_letter_with_two_meanings():
    kinds = {"k : ℕ", "k : Set ℕ", "n : ℕ"}
    assert sentence("To prove: `∑ k ∈ Finset.range n, k = n`.", "mathematician", set(), {"k", "n"}, {"k", "n"}, kinds) == \
        r"To prove: $\sum_{k < n} k = n$."
    assert sentence("To prove: `∑ i ∈ Finset.range n, k = n`.", "mathematician", set(), {"k", "n"}, {"k", "n"}, kinds) == \
        "To prove: `∑ i ∈ Finset.range n, k = n`."


@pytest.mark.parametrize("claim, words", [
    (r"s ∪ t = univ", r"$s \cup t = \alpha$"), (r"{x} = univ", r"$\{x\} = \alpha$"), (r"F 3 = univ", r"$F(3) = \alpha$"),
    (r"Set.range f = univ", r"$\operatorname{Set.range}(f) = \beta$"), (r"f '' s = univ", r"$f(s) = \beta$"),
    (r"f ⁻¹' (f '' s) = univ", r"$f^{-1}(f(s)) = \alpha$"),
])
def test_the_whole_space_is_the_one_that_the_other_side_lies_in(claim, words):
    line = "Given `α : Type u`, `β : Type v`, `s t : Set α`, `f : α → β`, `F : ℕ → Set α`, `x : α`. "
    assert given(line + f"To prove: `{claim}`.").endswith(f"To prove: {words}.")


def test_a_function_may_give_things_that_have_words_of_their_own():
    line = "Given `α : Type u`, `β : Type v`, `s : Set α`, `f : (a : α) → a ∈ s → Set β`. To prove: `s = ∅`."
    assert r"$f$ gives, for all $a \in \alpha$, if $a \in s$, a subset of $\beta$" in given(line)


def test_names_of_a_case_and_names_that_are_written_otherwise_now():
    note = "The `x`, `y` here are new variables, brought in by this case; they are not the earlier ones."
    assert given(f"Given `x y : ℕ`. {note} To prove: `x = y`.").endswith(
        "The $x$ and $y$ here are new; they are not the earlier ones. To prove: $x = y$.")
    note = "The `x` here is a new variable, brought in by this case; it is not the earlier `x`."
    other = "The `y` here is a new variable, brought in by an earlier step; it is not the earlier `y`."
    assert given(f"Given `x y : ℕ`. {note} {other} To prove: `x = y`.").endswith(
        "The $x$ and $y$ here are new; they are not the earlier ones. To prove: $x = y$.")
    note = "The earlier `x` is now shown as `x'`, the earlier `n` is now shown as `n'`."
    assert given(f"Given `x n : ℕ`. {note} To prove: `x = n`.").endswith(
        "The earlier $x$ is now written $x'$, the earlier $n$ is now written $n'$. To prove: $x = n$.")


def test_two_things_that_would_look_alike_are_told_in_full():
    """Proofs handed to a function are left out, "xn(⋯, k)", but not where two things then look the same."""
    line = "Given `xn : 0 < 1 → ℕ → ℕ`, `h : 0 < 1`, `h' : 0 < 1`, `k : ℕ`. To prove: `{}`."
    facts = ["h : 0 < 1", "h' : 0 < 1"]
    assert "xn" in given(line.format("xn h k = 0"), *facts)
    one, two = re.findall(r"xn[^=]*", given(line.format("xn h k = xn h' k"), *facts).partition("To prove")[2])
    assert one.strip(" $.") != two.strip(" $.")


def test_a_claim_that_reads_like_what_is_known_is_told_apart_from_it():
    """`1 < ↑b`, among the real numbers, where `1 < b` is known of the natural number b."""
    line = "Given `b : ℕ`, `h : 1 < b`. To prove: `1 < ↑b`."
    assert given(line, "h : 1 < b") == (
        r"What is given: $b \in \mathbb{N}$; and $1 < b$. To prove: $1 < b$. Lean tells this claim apart from the fact above that "
        "reads the same: the fact is `1 < b`, and the claim is `1 < ↑b`.")
    assert "Lean tells" not in given("Given `b : ℕ`, `h : 1 < b`. To prove: `0 < b`.", "h : 1 < b")


def test_an_average_is_told_apart_from_an_integral_once_in_a_part():
    """The sign `⨍` was told as an ordinary integral, in proofs where only the average is known to be at most 1."""
    noted: set[str] = set()
    claim = "To prove: `⨍⁻ (x : α), f x ∂μ ≤ 1`."
    note = _notes(claim, {}, noted)
    assert note.startswith(" Notation: `⨍`, here and below, is an average: the integral, divided by the measure of the whole space")
    assert not _notes("Proves `⨍⁻ (x : α), g x ∂μ ≤ 1`.", {}, noted) and not _notes("Proves `∫⁻ (x : α), g x ∂μ ≤ 1`.", {}, set())
    said = given("Given `α : Type u`, `μ : Measure α`, `f : α → ℝ≥0∞`. " + claim + note)
    assert r"To prove: $\fint_{\alpha} f(x) \, d\mu(x) \le 1$." in said
    assert said.endswith(r"The sign $\fint$ stands for an average, here and below: the integral, divided by the measure of the set under the sign "
                         "(of the whole space, if there is none). Where that measure is $0$ or infinite, the average is $0$.")


@pytest.mark.parametrize("claim, hides", [("𝓝 0 ≤ 𝓝 0", True), ("gcd = gcd", True), ("∀ (x y : α), x ≤ y ↔ x ≤ y", True),
                                          ("0 = 0", False), ("a + b = a + b", False), ("a < a", False), ("gcd < gcd", False), ("f a = a", False)])
def test_a_claim_that_seems_to_hold_by_itself_gets_a_word_on_what_lean_does_not_print(claim, hides):
    """With two topologies on one space Lean prints `𝓝 0 ≤ 𝓝 0`. A reader must take that for a claim that needs no proof."""
    said = given(f"Given `a b : ℕ`. To prove: `{claim}`.")
    assert ("Both sides read the same here. Lean does not print everything: if they are not the same, they differ in something that it "
            "leaves out, such as which order or which topology is meant." in said) == hides


@pytest.mark.parametrize("fact, words", [
    ("Maximal (fun y => y ∈ s) x", "$x$ is a maximal element of $s$"),
    ("Minimal (fun k => 0 < k ∧ p k) n", r"$n$ is minimal with $0 < n \land p(n)$"),
    ("Minimal p n", "$n$ is minimal among those that satisfy $p$"),
])
def test_least_and_greatest_elements(fact, words):
    line = f"Given `s : Set ℕ`, `p : ℕ → Prop`, `x n : ℕ`, `h : {fact}`. To prove: `n = 0`."
    assert f"and {words}. To prove" in given(line, f"h : {fact}")


def test_a_finite_set_of_all_elements_is_no_news_of_there_being_finitely_many():
    """`have := Fintype.ofFinite ι` where ι is finite from the start: Lean only gets hold of the set."""
    assert given("Given `ι : Type`, `inst✝ : Fintype ι`. To prove: `1 = 1`.").startswith(r"What is given: $\iota$ is a set; and $\iota$ is finite.")
    assert given("Given `ι : Type`, `inst✝ : Finite ι`, `this : Fintype ι`. To prove: `1 = 1`.").startswith(
        r"What is given: $\iota$ is a set; $\iota$ is finite; and a finite set that contains every element of $\iota$.")
