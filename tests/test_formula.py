"""Lean's printed formulas read and written as ordinary ones, or not at all."""
import pytest

from prooflens.formula import Unread, Writer, read
from prooflens.openings import _Speaker

NAMES = set("a b c d e f g h i k l m n p q r s t u x y z A B F I M N R X S μ ι σ".split())


def latex(lean, local):
    return Writer(local).write(read(lean))


@pytest.mark.parametrize("lean, written", [
    # What belongs to what: brackets where a reader would otherwise take it differently.
    ("a - (b - c)", "a - (b - c)"),
    ("a - b - c", "a - b - c"),
    ("a / (b * c)", r"\frac{a}{b \cdot c}"),
    ("-a ^ 2", "-a^{2}"),
    ("(-a) ^ 2", "(-a)^{2}"),
    ("f x ^ 2", "f(x)^{2}"),
    ("f (x ^ 2)", "f(x^{2})"),
    ("f (a b)", "f(a(b))"),
    ("√x + 1", r"\sqrt{x} + 1"),
    ("√(x + 1)", r"\sqrt{x + 1}"),
    ("∑ i ∈ s, f i + 1", r"(\sum_{i \in s} f(i)) + 1"),  # Lean's sum ends before the `+`
    ("(p → q) → r", r"(p \to q) \to r"),
    ("p → q → r", r"p \to (q \to r)"),
    ("s ∪ t ⊆ u", r"s \cup t \subseteq u"),
    # Composition in a category is written the other way round.
    ("f ≫ g", r"g \circ f"),
    ("(f ≫ g) ≫ h", r"h \circ (g \circ f)"),
    ("f ∘ g", r"f \circ g"),
    # Signs with an ordinary form.
    ("¬a = b", r"a \ne b"),
    ("↑n = m", "n = m"),
    ("a ≡ b [MOD n]", r"a \equiv b \pmod{n}"),
    ("n % 2 = 0", r"n \bmod 2 = 0"),
    ("∀ x ∈ s, ∃ y, f x < y", r"\forall x \in s,\ \exists y,\ f(x) < y"),
    ("{x ∈ s | p x}", r"\{x \in s \mid p(x)\}"),
    ("x ∈ Set.Icc a b", r"x \in [a, b]"),
    ("f '' s", "f(s)"),
    ("f^[n] x", r"f^{\circ n}(x)"),
    ("A ⊗[R] B", r"A \otimes_{R} B"),
    ("∫ x in a..b, f x", r"\int_{a}^{b} f(x) \, dx"),
    ("∫ x, f x ∂μ", r"\int f(x) \, d\mu(x)"),
    ("(i : ι) → M i", r"\prod_{i \in \iota} M(i)"),
    ("(i : ι) × M i", r"\coprod_{i \in \iota} M(i)"),
    ("A × (i : ι) × M i", r"A \times \coprod_{i \in \iota} M(i)"),
    ("((i : ι) × M i) × A", r"(\coprod_{i \in \iota} M(i)) \times A"),  # what the sign reaches is not left to guess
    ("M →A[R] N", r"M \overset{R\text{-alg., cont.}}{\to} N"),
    # Vectors, matrices, lists.
    ("![a, b]", "(a, b)"),
    ("!![a, b; c, d]", r"\begin{pmatrix} a & b \\ c & d \end{pmatrix}"),
    ("l ++ m = []", r"l \mathbin{+\!\!+} m = [\,]"),
    # Sums and unions, and what holds where they are taken.
    ("∑' (i : ι), f i", r"\sum_{i \in \iota} f(i)"),
    ("⋃ i, ⋃ (_ : i < a), M i", r"\bigcup_{i,\ i < a} M(i)"),
    ("∃ x, ∃ (h : x < a), q", r"\exists x,\ x < a \land q"),
    ("∀ (x : ι) (h : a < b), q", r"\forall x \in \iota,\ a < b \to q"),
    ("if h : a = b then x else y", r"\begin{cases} x & \text{if } a = b \\ y & \text{otherwise} \end{cases}"),
    ("(if a = b then x else y) ^ 2", r"(\begin{cases} x & \text{if } a = b \\ y & \text{otherwise} \end{cases})^{2}"),
    ("deriv f t", "f'(t)"),
    ("f =o[l] g", r"f = o(g) \text{ along } l"),
    ("- -a", "-(-a)"),
    # Lean needs no bracket here, and a reader would take the product first.
    ("a • b ⊗ₜ[R] f = b", r"a \cdot (b \otimes_{R} f) = b"),
    ("(a • b) ⊗ₜ[R] f = b", r"(a \cdot b) \otimes_{R} f = b"),
    ("a * f ∘ g", r"a \cdot (f \circ g)"),
    ("mapₐ f", r"\operatorname{map}_{a}(f)"),  # and not "mapa"
    # A structure of one thing and proofs is that thing.
    ("{ toFun := f, map_add' := ⋯ } x", "f(x)"),
    # Signs of categories: ⊗ there binds less than ≫, and elsewhere more than most.
    ("f ≫ g ⊗ₘ h", r"(g \circ f) \otimes h"),
    ("(f ◁ g) ▷ h ≫ k", r"k \circ ((f \triangleleft g) \triangleright h)"),
    ("f ◁ g ▷ h ≫ k", r"k \circ (f \triangleleft (g \triangleright h))"),
    ("(α_ X S R).hom", r"\operatorname{hom}(\alpha_{X, S, R})"),
    ("(f ∘ₘ g) ⊗ₘ h", r"(f \circ g) \otimes h"),
])
def test_a_formula_in_ordinary_signs(lean, written):
    assert latex(lean, NAMES) == written


@pytest.mark.parametrize("lean", [
    "↑(n - 1) = ↑n - 1",   # natural subtraction on one side only: without the arrows it would say n - 1 = n - 1
    "a < b < c",           # Lean has no such formula
    "T% s", "M →XYZ[R] N",  # another notation begins with a sign this file knows
    "let x := a; x",
    "l <*> m",             # not a sign this file knows
    "IsOpen[t] s",         # a parameter that must not be lost
    "f #[] = a", "f = [a, b]",  # an array is no size, and a list no interval
    "{ x := a, y := b }",  # only a structure with one thing in it and proofs is that thing
    "∃ (_ : A), p",        # nothing tells whether A is a fact or a set
    "(a + b", "a + ", "",
])
def test_what_cannot_be_read_for_certain_is_not_read(lean):
    with pytest.raises(Unread):
        latex(lean, NAMES)
    assert _Speaker(set(), NAMES).short(lean) == f"`{lean}`"  # it stands in Lean's own text then


def test_a_name_of_the_proof_is_not_taken_for_a_constant():
    assert latex("Ioi a", {"a"}) == r"\{t \mid t > a\}"
    assert latex("Ioi a", {"a", "Ioi"}) == r"\mathit{Ioi}(a)"


# Lean's own parser disagreed with these readings, or a reader was misled by what was written.
@pytest.mark.parametrize("lean, local", [
    ("(Π₀ (i : ι), M i) = N", NAMES),  # Π₀ binds i
    ("F.obj X⟦n⟧", NAMES),  # the shift of F.obj X, not of X
    ("p ∈ R[X]", {"p", "R", "X"}),  # polynomials, though X is something else here
    ("p ∈ R⟦X⟧", {"p", "R", "X"}),
    ("f = (g i).p", {"f", "g", "i", "p"}),  # the part p of g i, beside a p of the proof's own
])
def test_what_would_mislead_stays_in_lean(lean, local):
    with pytest.raises(Unread):
        latex(lean, local)


def test_the_same_signs_where_they_do_not_mislead():
    assert latex("p ∈ R[X]", {"p", "R"}) == "p \\in R[X]"
    assert latex("Ideal.span s = I", NAMES)
    assert "[[X]]" in latex("f R⟦X⟧ = s", {"f", "R", "s"})
    assert latex("f = (g i).p", {"f", "g", "i"})


def test_two_different_arrows_keep_a_bracket():
    assert latex("R → G →₀ A", {"R", "G", "A"}).startswith(r"R \to (G ")
    assert latex("p → q → r", NAMES) == r"p \to (q \to r)"


# Signs that say something else on paper than the ones Lean prints: found by checking every sign
# against Mathlib's definitions.
@pytest.mark.parametrize("lean, written", [
    ("⋃ y ∈ range f, M y", r"\bigcup_{y \in \operatorname{range}(f)} M(y)"),  # the values of f, not y < f
    ("∑ i ∈ range n, f i", r"\sum_{i < n} f(i)"),
    ("fun x y => f x", r"x \mapsto (y \mapsto f(x))"),  # not a function of a pair
    ("M ⧸ I • ⊤", r"M / (I \cdot \top)"),
    ("a ⇨ ⊥ = b", r"(a \Rightarrow \bot) = b"),
    ("A ≃ₗ[R] M →ₗ[R] N", r"A \overset{R\text{-lin.}}{\simeq} (M \overset{R\text{-lin.}}{\to} N)"),
    ("⟪x, y⟫_ℂ", r"\langle x, y \rangle_{\mathbb{C}}"),
    ("⟨x, y⟩", "(x, y)"),  # a pair, and no inner product
    ("⟨x, ⋯⟩ = y", "x = y"),
    ("A ⊕ B", r"A \amalg B"),  # a disjoint union, not a direct sum
    ("𝓟 s", r"\operatorname{principal}(s)"),  # not the power set
    ("X⟦1⟧", "X[1]"),  # a shift, not power series
    ("x * g • b", r"x \cdot (g \cdot b)"),
    ("s ∪ t ∩ u", r"s \cup (t \cap u)"),
    ("⋂ i, M i ∩ t", r"\bigcap_{i} (M(i) \cap t)"),
    ("(fun x => f x) '' s", r"\{f(x) \mid x \in s\}"),  # not the value at s
    ("⌊x⌋₊", r"\lfloor x \rfloor_{+}"),
    ("sᶜ", r"s^{\complement}"),
    ("{d | d ∣ n}", r"\{d : d \mid n\}"),
    ("p /ₘ q * r", r"(p \mathbin{\text{div}} q) \cdot r"),
    ("(fun x => f x)⁻¹", r"x \mapsto (f(x))^{-1}"),  # 1 / f, not the inverse function
    ("Function.support f", r"\{f \ne 0\}"),
    ("tsupport f", r"\overline{\{f \ne 0\}}"),
    ("Finset.Icc a b", r"\{v \mid a \le v \le b\}"),
    ("𝓕⁻ f", r"\mathcal{F}^{-1}(f)"),
])
def test_a_sign_says_on_paper_what_it_says_in_lean(lean, written):
    assert latex(lean, NAMES) == written


def test_intervals_go_by_the_kind_of_number():
    def of(kind, lean="Ioi a"):
        writer = Writer({"a", "b", "x"})
        writer.types = {"a": kind, "b": kind, "x": kind}
        return writer.write(read(lean))
    assert of("ℝ") == r"(a, \infty)"
    assert of("ℝ≥0∞") == r"\{t \mid t > a\}"  # with ∞ in it
    assert of("ℕ", "Set.Icc a b") == r"\{t \mid a \le t \le b\}" and of("ℝ", "Set.Icc a b") == "[a, b]"
    assert of("ℝ", "x ∈ Ioi 0") == r"x \in (0, \infty)" and of("ℝ≥0∞", "x ∈ Ioi 0") == r"x \in \{t \mid t > 0\}"


@pytest.mark.parametrize("lean", ["f⁻¹ x = y", "(f ^ n) x = y", "1 n = m", "(∫ x, f x ∂μ) = (∫⁻ x, f x ∂μ).toReal", "(a, b, c).2 = x"])
def test_a_sign_with_two_meanings_stays_in_lean(lean):
    with pytest.raises(Unread):
        latex(lean, NAMES)


def test_numbers_that_may_become_equal_keep_their_arrows():
    writer = Writer({"a", "b", "x"})
    writer.types = {"a": "ℕ", "b": "ℕ", "x": "R"}
    assert writer.write(read("↑a = ↑b")) == "a = b"
    writer.lossy = True  # 2 = 9 in ZMod 7
    for lean in ("↑a = ↑b", "↑a = 0", "IsUnit ↑a"):
        with pytest.raises(Unread):
            writer.write(read(lean))
    assert writer.write(read("↑a * x = 0")) == r"a \cdot x = 0"
    said = _Speaker(set(), {"p"}, {"p"}, {"p : ℕ", "inst : CommRing R"})
    assert said.short("↑p = 0") == "`↑p = 0`"
    assert _Speaker(set(), {"p"}, {"p"}, {"p : ℕ", "inst : Field K", "inst : CharZero K"}).short("↑p = 0") == "$p = 0$"


def test_two_names_that_look_the_same_are_refused():
    with pytest.raises(Unread):
        latex("c'_1 = c₁'", {"c'_1", "c₁'"})


def test_the_product_of_arithmetic_functions_is_a_convolution():
    said = _Speaker(set(), {"f", "g", "n"}, {"f", "g", "n"}, {"f : ArithmeticFunction R", "g : ArithmeticFunction R", "n : ℕ"})
    assert said.short("(f * g) n = 0") == r"$(f \ast g)(n) = 0$"
    assert said.short("f n * g n = 0") == r"$f(n) \cdot g(n) = 0$"
    assert said.short("f * g = 1") == "`f * g = 1`"  # 1 is not the function that is 1 everywhere


@pytest.mark.parametrize("kind, written", [("ℝ → ℝ", r"\frac{1}{f}"), ("G →* H", r"\frac{1}{f}"), ("α ≃ β", "f^{-1}"), ("Perm α", "f^{-1}"), ("G", "f^{-1}")])
def test_the_reciprocal_of_a_function_is_not_its_inverse(kind, written):
    writer = Writer({"f", "g"})
    writer.types = {"f": kind}
    assert writer.write(read("f⁻¹ = g")) == written + " = g"
