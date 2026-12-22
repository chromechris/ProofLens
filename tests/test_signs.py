"""Slips of writing that change what a formula says: each repair puts its own slip right, does
nothing when done again, and leaves alone what only looks like it."""
import pytest

from prooflens import names, signs


def fixed(text, record, objects=frozenset(), lean_reader=False):
    done = signs.over_the_right_way(signs.put_right(signs.code(text), record, set(objects), lean_reader), record)
    again = signs.over_the_right_way(signs.put_right(signs.code(done), record, set(objects), lean_reader), record)
    assert again == done
    return done


@pytest.mark.parametrize("said, record, right", [
    # The braces of a set: V = {1} displays as V = 1.
    (r"$V = {1}$ and $\psi \in {1}$", "`V = {1}`", r"$V = \{1\}$ and $\psi \in \{1\}$"),
    (r"the set \{1\} is open, so {1} is", "`IsOpen {1}`", r"the set $\{1\}$ is open, so $\{1\}$ is"),
    ("the singleton set $1$ is open", "`IsOpen {1}`", r"the singleton set $\{1\}$ is open"),
    (r"$\text{Ideal}.span {X} \le J$", "`Ideal.span {X} ≤ J`", r"$\text{Ideal}.span \{X\} \le J$"),
    # The power of a value, and not a value at a power.
    (r"$\psi a^n \in U$", "`ψ a ^ n ∈ U`", r"$(\psi a)^n \in U$"),
    (r"$f_1 x^{2k} = 1$", "`f₁ x ^ (2 * k) = 1`", r"$(f_1 x)^{2k} = 1$"),
    # Power series.
    (r"$k\langle X \rangle$ and $k(X)$", "`maximalIdeal k⟦X⟧`", "$k[[X]]$ and $k[[X]]$"),
    # The image of a set, and Lean's names for intervals.
    (r"$\int_{f^{''}(a, b)} g$", "`∫ u in f '' Ioo a b, g u`", r"$\int_{f((a, b))} g$"),
    (r"$f''[a, b] \setminus f(\text{Ioo } a, b)$", "`f '' Icc a b \\ f '' Ioo a b`", r"$f([a, b]) \setminus f((a, b))$"),
    # Signs with a meaning of their own.
    (r"$f(p) \cup f(q) = M$", "`map f p ⊔ map f q = ⊤`", r"$f(p) \sqcup f(q) = M$"),
    (r"$A =^\mu B$", "`A =ᵐ[volume] B`", r"$A =_{\text{a.e.}} B$"),
    (r"$s$ in $M^{m^{op}}$", "`s : Set Mᵐᵒᵖ`", r"$s$ in $M^{\text{op}}$"),
    (r"$T \twoheadrightarrow R$", "`T ⋙ R`", r"$T \ggg R$"),
    # What ends or breaks a formula, and LaTeX in quoted code.
    (r"$(\text{Away } r\).x$", "`(Away r).x`", r"$(\text{Away } r).x$"),
    (r"`Y \longrightarrow X \cdots`", "`Y ⟶ X ⋯`", "`Y ⟶ X ⋯`"),
    # Lean's names for nameless things, and its words.
    (r"Given $\text{inst}^{\uplus^2} : \text{CommRing } R$", "`inst✝² : CommRing R`", r"Given $\text{CommRing } R$"),
    ("The tactic `by` opens it.", "", "The keyword `by` opens it."),
    ("The block `` proves it.", "", "The block proves it."),
    ("the symmetry of $E$ is continuous", "`E : X ≃ Y`, `Continuous E.symm`", "the inverse of $E$ is continuous"),
    # Structures: weaker or stronger than Lean's.
    ("Let $R$ and $S$ be rings", "`inst : Semiring R`, `inst' : CommSemiring S`", "Let $R$ and $S$ be semirings"),
    (r"a function $f : X \to Y$", "`f : X ⟶ Y`", r"a morphism $f : X \to Y$"),
    (r"a group $G$, a function $f: G \to G$ and the function $g$", "`f : G →* G`, `g : R →+* S`",
     r"a group $G$, a homomorphism $f: G \to G$ and the ring homomorphism $g$"),
    (r"A function $T : E \to F$, a function $\phi : A \to B$", "`T : E →L[ℝ] F`, `φ : A →ₐ[R] B`",
     r"A continuous linear map $T : E \to F$, an algebra homomorphism $\phi : A \to B$"),
    # A function applied: f'x reads as a product.
    (r"$f'x \cdot g x$", "`f' g : ℝ → ℝ`, `f' x * g x`", r"$f'(x) \cdot g(x)$"),
    (r"$\text{if } p \, a \text{ then}$", "`p : α → Prop`, `if p a then b`", r"$\text{if } p(a) \text{ then}$"),
])
def test_a_slip_is_put_right_from_lean_s_text(said, record, right):
    assert fixed(said, record) == right


@pytest.mark.parametrize("said, record", [
    (r"$x^{1} + a_{1} + \frac{1}{2} + \text{1}$", "`V = {1}`"),      # LaTeX's own braces
    (r"${x} = 2$", "`V = {1}`"),                                       # no set of Lean's
    (r"$\psi(a)^n$ and $(\psi a)^n$", "`ψ a ^ n`"),
    (r"$f x^2$", "`f x ^ 2 + f (x ^ 2)`"),                             # either may be meant
    (r"$g f x^2$", "`g f x ^ 2`"),                                     # (g f x)², not g (f x)²
    (r"$\operatorname{essSup} f \mu$", "`f : α → ℝ`, `essSup f μ`"),  # f is an argument here
    (r"$f x y$", "`f : ℕ → ℕ → ℕ`, `f x y`"),
    (r"$k(X)$", "`RatFunc k`, `k⟦X⟧`"),
    (r"$f''(x)$", "`f'' x`, `f '' s`"),                                # a function called f''
    (r"$A \cup B$", "`A ∪ B`, `p ⊔ q`"),
    (r"$f \, d\mu$", "`f : α → ℝ`, `∫ x, f x ∂μ`"),
    ("Let $R$ be a ring", "`inst : CommRing R`"),
    ("$f$ is a ring homomorphism and $R$ is a ring", "`Semiring S`, `Ring R`"),
    (r"a function $f : X \to Y$", "`f : X → Y`"),
    (r"a function $f : X \to Y$", "`f : X → Y`, `f : X →* Y`"),       # two of that name
    (r"a function $f(x)$", "`f : X →* Y`"),                             # its value
    (r"$\sum_{i \in \text{Icc}(1, n)} i$ over $\text{Icc}(1, n)$", "`∑ i ∈ Finset.Icc 1 n, i`"),
    ("by symmetry, and the symmetry of the relation", "`E.symm`, `E : X ≃ Y`"),
])
def test_what_only_looks_like_a_slip_is_left_alone(said, record):
    assert fixed(said, record) == said


def test_lean_s_own_notation_stays_for_who_is_learning_lean():
    record = "`f : ℝ → ℝ`, `f x ∈ Ioo a b`"
    said = r"$f x \in \text{Ioo } a \, b$"
    assert fixed(said, record, lean_reader=True) == said
    assert fixed(said, record) == r"$f(x) \in (a, b)$"


def test_a_variable_written_as_a_command_is_the_variable():
    assert fixed(r"$\R \le S$", "`R : Sieve X`", {"R", "S"}) == r"$R \le S$"
    assert fixed(r"$x \in \R$", "`x : ℝ`", {"x"}) == r"$x \in \R$"


FINITE = "`H : ∀ r ∈ s, Algebra.FinitePresentation R (Localization.Away r)`"


@pytest.mark.parametrize("said, record, right", [
    ("a domain $S$ and an algebra $R$ over $S$", "`inst : Algebra R S`", "a domain $S$ and an algebra $S$ over $R$"),
    ("$R$ is an algebra over $S$.", "`Algebra R S`", "$S$ is an algebra over $R$."),
    ("the algebra $R$ is finitely presented over the localization $S[1/r]$", FINITE,
     "the localization $S[1/r]$ is finitely presented over $R$"),
    (r"$R$ has a finite presentation over the localization of $S$ away from every $r \in s$", FINITE,
     r"the localization of $S$ away from every $r \in s$ has a finite presentation over $R$"),
])
def test_over_told_backwards_is_turned_round(said, record, right):
    assert fixed(said, record) == right
    assert fixed(right, record) == right


@pytest.mark.parametrize("said, record", [
    ("$R$ is an algebra over $S$", "`Algebra R S`, `Algebra S R`"),   # both are there
    ("$R$ is an algebra over $k$", "`Algebra R S`"),                   # nothing to compare with
    ("$E$ is finite over $K$", "`Module K E`"),
])
def test_over_is_left_alone_where_lean_does_not_contradict_it(said, record):
    assert fixed(said, record) == said


@pytest.mark.parametrize("condition, words", [
    ("FiniteDimensional ℝ E", r"$E$ is finite-dimensional over $\mathbb{R}$"),
    ("CompactSpace A", "$A$ is compact"),
    ("RingHomSurjective τ₁₂", r"$\tau_{12}$ is surjective"),
    ("Function.Bijective ⇑(ConcreteCategory.hom f)", "$f$ is bijective"),
    ("ContinuousOn f (Icc a b)", "$f$ is continuous on $[a, b]$"),
    ("T.EssSurj", "the functor $T$ is essentially surjective"),
    ("CompactSpace (A × B)", ""), ("HasEnoughRootsOfUnity M n", ""), ("Finite G H", ""),  # Lean's words then
])
def test_a_condition_in_ordinary_words(condition, words):
    assert signs.in_words(condition) == words


def test_a_group_told_as_less_than_a_group_is_noticed():
    line = "Given `inst✝¹ : CommGroup α`, `inst✝ : Preorder α`, `s : Set α`. To prove: `IsOpen s`."
    assert names.unsaid_structures(r"Let $\alpha$ be an ordered monoid.", line) == ["CommGroup α"]
    assert names.unsaid_structures(r"Let $\alpha$ be an ordered commutative group.", line) == []
    assert names.unsaid_structures("Let $s$ be open.", line) == []  # says nothing of α


def test_brackets_that_do_not_match_are_reported():
    assert "do not match" in signs.unclosed(r"so $f(g(x) = 1$")
    assert signs.unclosed(r"$x \in [0, 1)$ and $\left( a \right]$ and `f (x`") == ""


DUAL = ("Given `A : Type u_1`, `G : Type u_2`, `inst✝³ : Monoid A`, `inst✝² : Group G`, `inst✝¹ : IsTopologicalGroup G`, "
        "`inst' : CompactSpace A`. To prove: `DiscreteTopology (PontryaginDual A)`.")
MAP = ("Given `A : Type u_1`, `G : Type u_2`, `inst✝ : IsTopologicalGroup G`, `f : A → G`, `hf : Continuous f`, `x : ℝ`, "
       "`hx : x ∈ Icc 0 1`. To prove: `P f x`.")


@pytest.mark.parametrize("said, line, facts, missing", [
    # G is a variable of the section, with no part in this theorem; and "compact" is there.
    ("Let $A$ be a compact monoid.", DUAL, {"inst✝¹", "inst'"}, []),
    ("Let $A$ be a monoid.", DUAL, {"inst✝¹", "inst'"}, ["CompactSpace A"]),
    ("Let $A$ be a compact monoid and $G$ a group.", DUAL, {"inst✝¹", "inst'"}, ["IsTopologicalGroup G"]),  # spoken of
    (r"Let $f$ be continuous and $x \in [0, 1]$.", MAP, {"inst✝", "hf", "hx"}, ["IsTopologicalGroup G"]),   # f goes into G
    (r"Let $f$ be continuous and $x \in (0, 1]$.", MAP, {"hf", "hx"}, ["x ∈ Icc 0 1"]),
])
def test_only_conditions_that_matter_and_are_not_said_are_added(said, line, facts, missing):
    assert names.unsaid(said, line, facts) == missing
