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
    ("p → q → r", r"p \to q \to r"),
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
])
def test_a_formula_in_ordinary_signs(lean, written):
    assert latex(lean, NAMES) == written


@pytest.mark.parametrize("lean", [
    "↑(n - 1) = ↑n - 1",   # natural subtraction on one side only: without the arrows it would say n - 1 = n - 1
    "a < b < c",           # Lean has no such formula
    "T% s", "M →A[R] N",   # another notation begins with a sign this file knows
    "(i : ι) × M i",       # the second part depends on the first
    "p on x",
    "let x := a; x",
    "l ++ m",              # not a sign this file knows
    "(a + b", "a + ", "",
])
def test_what_cannot_be_read_for_certain_is_not_read(lean):
    with pytest.raises(Unread):
        latex(lean, NAMES)
    assert _Speaker(set(), NAMES).short(lean) == f"`{lean}`"  # it stands in Lean's own text then


def test_a_name_of_the_proof_is_not_taken_for_a_constant():
    assert latex("Ioi a", {"a"}) == r"(a, \infty)"
    assert "infty" not in latex("Ioi a", {"a", "Ioi"})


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
    assert latex("p → q → r", NAMES) == r"p \to q \to r"
