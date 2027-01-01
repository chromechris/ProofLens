"""Lean's printed formulas read and written as ordinary ones, or not at all."""
import os
import subprocess
import sys
from pathlib import Path

import pytest

from prooflens.formula import Unread, Writer, defined, evaluated, own_letters, read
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
    ("⨍ x, f x ∂μ", r"\fint f(x) \, d\mu(x)"),  # an average
    ("⨍⁻ x in s, f x ∂μ", r"\fint_{s} f(x) \, d\mu(x)"),
    ("∫ _x, c ∂μ", r"\int c \, d\mu"),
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
    "X ^⦋n⦌", "⦋n⦌₂", "X _⦋n⦌ x",  # signs beside the ones for a simplicial object
    "f #[] = a", "f = [a, b]",  # an array is no size, and a list no interval
    "{ unmop := a }", "{ left := a, w := ⋯ }",  # one thing and proofs: it is that thing only where that is known of the structure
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
])
def test_what_would_mislead_stays_in_lean(lean, local):
    with pytest.raises(Unread):
        latex(lean, local)


def test_the_same_signs_where_they_do_not_mislead():
    assert latex("p ∈ R[X]", {"p", "R"}) == "p \\in R[X]"
    assert latex("Ideal.span s = I", NAMES)
    assert "[[X]]" in latex("f R⟦X⟧ = s", {"f", "R", "s"})
    assert latex("f = (g i).p", {"f", "g", "i"}) == r"f = \operatorname{p}(g(i))"
    # The part p of g i, beside a p of the proof's own: with its dot it is not taken for that one.
    assert latex("f = (g i).p", {"f", "g", "i", "p"}) == r"f = g(i).\operatorname{p}"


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
    assert of("ℕ", "Set.Icc a b") == r"\{t \in \mathbb{N} \mid a \le t \le b\}" and of("ℝ", "Set.Icc a b") == "[a, b]"
    assert of("ℝ", "x ∈ Ioi 0") == r"x \in (0, \infty)" and of("ℝ≥0∞", "x ∈ Ioi 0") == r"x \in \{t \mid t > 0\}"


@pytest.mark.parametrize("lean", ["f⁻¹ x = y", "(f ^ n) x = y", "1 n = m", "(∫ x, f x ∂μ) = (∫⁻ x, f x ∂μ).toReal", "(⨍ x, f x ∂μ) = (⨍⁻ x, f x ∂μ).toReal", "(a, b, c).2 = x"])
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


KINDS = {"n": "ℕ", "k": "ℕ", "z": "ℤ", "p": "ℕ+", "x": "ℝ", "y": "ℝ", "u": "ℕ → ℕ", "f": "ℕ → ℝ", "g": "ℝ → ℝ", "s": "Finset ℕ", "S": "Set ℝ"}


@pytest.mark.parametrize("lean, written", [
    # No one is to take the numbers from 1 to n for the real interval [1, n].
    ("k ∈ Finset.Icc 1 n", r"k \in \{t \in \mathbb{N} \mid 1 \le t \le n\}"),
    ("z ∈ Set.Ioo 0 5", r"z \in \{t \in \mathbb{Z} \mid 0 < t < 5\}"),
    ("p ∈ Set.Ici p", r"p \in \{t \in \mathbb{N}_{>0} \mid t \ge p\}"),
    ("n ∈ Finset.Ico (u k) (u n)", r"n \in \{t \in \mathbb{N} \mid u(k) \le t < u(n)\}"),
    ("(Set.Icc 1 n)ᶜ", r"\{t \in \mathbb{N} \mid 1 \le t \le n\}^{\complement}"),
    ("#(Finset.Icc 1 5) = 5", r"|\{t \mid 1 \le t \le 5\}| = 5"),  # of what kind these are nothing says
    ("x ∈ Set.Icc 0 1", r"x \in [0, 1]"),
    ("interior (Set.Icc x y)", r"\operatorname{interior}([x, y])"),
    # What a function is taken of may be something else than what stands beside its values.
    ("f '' Ioi 0 ⊆ S", r"f(\{t \mid t > 0\}) \subseteq S"),
    # `range n` holds the n numbers below n, and `Fin n` too.
    ("k ∈ Finset.range n", r"k \in \{0, \ldots, n - 1\}"),
    ("s ∪ Finset.range n", r"s \cup \{0, \ldots, n - 1\}"),
    ("↑(Finset.range n) ⊆ S", r"\{0, \ldots, n - 1\} \subseteq S"),
    ("∑ k ∈ Finset.range n, f k", r"\sum_{k < n} f(k)"),
    ("Finset.range 3", r"\{0, 1, 2\}"),
    ("Finset.range 0", r"\emptyset"),
    ("Fin n.succ", r"\{0, \ldots, n\}"),
    ("n ∈ ℕ∞ω", r"n \in \mathbb{N} \cup \{\infty, \omega\}"),  # how often a function can be derived; ω: analytic
])
def test_sets_of_whole_numbers(lean, written):
    writer = Writer(set(KINDS))
    writer.types = dict(KINDS)
    assert writer.write(read(lean)) == written


@pytest.mark.parametrize("lean, written", [
    # The range speaks of the i outside, and the sum runs over an i of its own.
    ("∑ i ∈ Finset.range (i + 1), f i = b", r"\sum_{j < i + 1} f(j) = b"),
    ("∏ i ∈ {i}, a i", r"\prod_{j \in \{i\}} a(j)"),
    ("∑ i ∈ i.divisors, i.succ", r"\sum_{j \in \operatorname{divisors}(i)} \operatorname{succ}(j)"),
    ("∑ i ∈ s i, ∑ i ∈ t i, f i", r"\sum_{i' \in s(i)} (\sum_{j \in t(i')} f(j))"),  # three of them, and no more letters
    ("∫ x in a..x, f x", r"\int_{a}^{x} f(v) \, dv"),
    ("∫ x, f x ∂g x", r"\int f(v) \, dg(x)(v)"),
    ("∀ᶠ (x : S) in 𝓝 x, f x = g x", r"\text{eventually for }v \in S\text{ along }\mathcal{N}(x),\ f(v) = g(v)"),
    ("{x ∈ s x | p x}", r"\{v \in s(x) \mid p(v)\}"),
    ("∀ (i : Fin n) (n : Fin i), f i n = 0", r"\forall i \in \{0, \ldots, n - 1\}, j \in \{0, \ldots, i - 1\},\ f(i, j) = 0"),
    # Here one letter means one thing, or the letter of a set in the range is the set's own.
    ("∑ i ∈ s, f i", r"\sum_{i \in s} f(i)"),
    ("∀ (n : ℕ) (i : Fin n), f i n = 0", r"\forall n \in \mathbb{N}, i \in \{0, \ldots, n - 1\},\ f(i, n) = 0"),
])
def test_a_sum_whose_letter_stands_in_its_range_too_gets_a_letter_of_its_own(lean, written):
    assert Writer(NAMES).write(own_letters(read(lean), NAMES)) == written


@pytest.mark.parametrize("lean, written", [
    # Lean tells the two apart by its rules on what a letter reaches; a reader who meets x twice takes it for one thing.
    ("x ∈ {x | p x}", r"x \in \{v \mid p(v)\}"),
    ("∀ x, x ∈ {x | p x}", r"\forall x,\ x \in \{v \mid p(v)\}"),
    ("{x | ∃ x, p x}", r"\{x \mid \exists v,\ p(v)\}"),
    ("∫ x in {x | 2 < x}, f x ∂μ", r"\int_{\{v \mid 2 < v\}} f(x) \, d\mu(x)"),
    ("(fun x => f x) x = f x", r"(v \mapsto f(v))(x) = f(x)"),
    # Side by side they do not meet.
    ("{x | p x} = {x | q x}", r"\{x \mid p(x)\} = \{x \mid q(x)\}"),
])
def test_a_letter_has_one_meaning_in_a_formula(lean, written):
    assert Writer(NAMES).write(own_letters(read(lean), NAMES)) == written


def test_new_letters_are_the_same_in_every_run():
    # Python goes through a set of names in another order each time it is started, so a proof read twice had other letters.
    code = ("import sys\n"
            "from prooflens.formula import Writer, evaluated, own_letters, read\n"
            "names = set('a f g s u x y z'.split())\n"
            "for lean in 'f x y z ∧ ∃ x y z, g x y z', '(fun u => ∃ x y z, g u x y z) (f x y z)':\n"
            "    sys.stdout.buffer.write((Writer(names).write(own_letters(evaluated(read(lean), frozenset(names)), names)) + '\\n').encode())\n")
    written = {subprocess.run([sys.executable, "-X", "utf8", "-c", code], env={**os.environ, "PYTHONHASHSEED": seed}, check=True,
                              cwd=Path(__file__).resolve().parent.parent, capture_output=True).stdout.decode() for seed in "0123"}
    assert written == {"f(x, y, z) \\land (\\exists t, v, w,\\ g(t, v, w))\n\\exists t, v, w,\\ g(f(x, y, z), t, v, w)\n"}


@pytest.mark.parametrize("lean, written", [
    ("(fun x => x + 1) a", "a + 1"),
    ("2 * (fun x => x + 1) a", r"2 \cdot (a + 1)"),
    ("(fun x => x ^ 2) (a + b)", "(a + b)^{2}"),
    ("(fun x y => x + y) a", r"y \mapsto a + y"),
    ("(fun x => f x) a b", "f(a, b)"),
    ("(fun f => f a) (fun x => x + b)", "a + b"),
    ("(a, b).1 = (a, b).2", "a = b"),
    ("(fun x => (x, b).1) a", "a"),
    ("{ left := a, right := b }.left", "a"),
    # The z that is put in is not the z of the sum, and the new letter is none that the proof has.
    ("(fun y => ∑ z ∈ s, (z + y)) z", r"\sum_{v \in s} (v + z)"),
    ("(fun x => ∃ x, p x) a", r"\exists x,\ p(x)"),
    # An equation between a function's value and the same worked out keeps saying what it says.
    ("(fun x => x + 1) a = a + 1", r"(x \mapsto x + 1)(a) = a + 1"),
    # Nothing here is written out before what it is given.
    ("(f a) x", "f(a)(x)"),
    ("s.insert a", r"\operatorname{insert}(s, a)"),
    # What would be written twice at length stays.
    ("(fun x => x + x) (∑ i ∈ s, (f i a b c d + g i a b c d + h i a b c d + k i a b c d + l i a b c d + m i a b c d))",
     r"(x \mapsto x + x)(\sum_{i \in s} (f(i, a, b, c, d) + g(i, a, b, c, d) + h(i, a, b, c, d) + k(i, a, b, c, d) + l(i, a, b, c, d) + m(i, a, b, c, d)))"),
])
def test_a_function_written_out_before_what_it_is_given_is_shown_as_its_value(lean, written):
    assert Writer(NAMES).write(own_letters(evaluated(read(lean), frozenset(NAMES)), NAMES)) == written


@pytest.mark.parametrize("lean, written", [
    ("{ left := a, right := b } ⟶ c", r"(\operatorname{left} \colon a,\ \operatorname{right} \colon b) \longrightarrow c"),
    ("{ a := a, b := b }", "(a, b)"),  # each part has the name of what is put there
    ("{ toFun := f, invFun := g } x", "f(x)"),
])
def test_a_structure_is_told_by_its_parts(lean, written):
    assert latex(lean, NAMES) == written


def test_a_value_is_told_from_a_part_of_a_structure():
    """`x : ℕ := 5` and `f : { left := a } ⟶ c`: the first sign := of a line need not be the one before a value."""
    assert defined("ℕ := { left := a }.left") == ("ℕ", "{ left := a }.left")
    assert defined("{ left := a, right := b } ⟶ c") == ("{ left := a, right := b } ⟶ c", "")
    assert defined("{ left := a } ⟶ c := f { x := a }") == ("{ left := a } ⟶ c", "f { x := a }")
    assert defined("ℕ") == ("ℕ", "")


@pytest.mark.parametrize("lean, written", [
    ("R[X][X]", "R[X][X]"),
    ("(↥R[s])[X]", "R[s][X]"),
    ("(R ⧸ I)[X]", "(R / I)[X]"),
    ("(ZMod 5)[X]", r"(\operatorname{ZMod}(5))[X]"),
])
def test_polynomials_over_a_ring_that_is_itself_made_of_others(lean, written):
    assert latex(lean, NAMES - {"X"}) == written
    with pytest.raises(Unread):  # the X of the proof is not the one that Lean means
        latex(lean, NAMES)


def test_names_of_the_library_at_the_root_and_beside_those_of_the_proof():
    assert latex("_root_.abs x", NAMES) == latex("abs x", NAMES) == r"\operatorname{abs}(x)"
    # The p of D is not the p of the proof, and is not written like it.
    assert latex("D.p i = p i", {"D", "i"}) == r"\operatorname{p}(D, i) = p(i)"
    assert latex("D.p i = p i", {"D", "i", "p"}) == r"D.\operatorname{p}(i) = p(i)"
    assert latex("(f x).p i = p i", {"f", "x", "i", "p"}) == r"f(x).\operatorname{p}(i) = p(i)"
    # What is said of the whole set is written as it is of any other.
    assert latex("Finset.univ.card = s.card", NAMES) == r"\operatorname{card}(\operatorname{Finset.univ}) = \operatorname{card}(s)"
    assert latex("Finset.univ.sum f", NAMES) == r"\operatorname{sum}(\operatorname{Finset.univ}, f)"


@pytest.mark.parametrize("lean, written", [
    ("⦋n⦌ ⟶ ⦋m⦌", r"[n] \longrightarrow [m]"),
    ("x ∈ X _⦋n + 1⦌", r"x \in X_{n + 1}"),
    ("nerve X _⦋n⦌", r"\operatorname{nerve}(X)_{n}"),  # Lean's sign takes all that stands before it
    ("f (X _⦋n⦌)", "f(X_{n})"),
    # A function that has a value only where something holds.
    ("(a : A) → a ∈ s → B", r"\prod_{a \in A,\ a \in s} B"),
    ("((a : A) → a ∈ s → p a) → B", r"(\prod_{a \in A,\ a \in s} p(a)) \to B"),
])
def test_signs_that_long_proofs_brought(lean, written):
    assert latex(lean, NAMES) == written


@pytest.mark.parametrize("lean, written", [
    # `n.succ` is n + 1 where n is a natural number, with the brackets that a sum needs.
    ("2 * n.succ", r"2 \cdot (n + 1)"),
    ("k - n.succ", "k - (n + 1)"),
    ("n.succ - k", "n + 1 - k"),
    ("x ^ n.succ", "x^{n + 1}"),
    ("n.succ !", "(n + 1)!"),
    ("n.succ.succ", "n + 1 + 1"),
    ("(n * k).succ * 2", r"(n \cdot k + 1) \cdot 2"),
    ("(u n).succ = k", "u(n) + 1 = k"),
    ("u n.succ", "u(n + 1)"),
    ("∀ (m : ℕ), m.succ ≤ n", r"\forall m \in \mathbb{N},\ m + 1 \le n"),
    ("Fin n.succ.succ", r"\{0, \ldots, n + 1\}"),
    # In other kinds it is a function like any other: from Fin n it leads to Fin (n + 1).
    ("p.succ", r"\operatorname{succ}(p)"),
    ("∀ (i : Fin n), i.succ = x", r"\forall i \in \{0, \ldots, n - 1\},\ \operatorname{succ}(i) = x"),
])
def test_the_successor_of_a_natural_number(lean, written):
    writer = Writer(set(KINDS))
    writer.types = dict(KINDS)
    assert writer.write(read(lean)) == written


def test_the_statement_that_the_successor_is_one_more_stays_in_lean():
    """Else it would read `n + 1 = n + 1`."""
    writer = Writer({"n"})
    writer.types = {"n": "ℕ"}
    for lean in ("n.succ = n + 1", "∀ (k : ℕ), k.succ = k + 1"):
        with pytest.raises(Unread):
            writer.write(read(lean))


@pytest.mark.parametrize("lean, of", [
    # Which whole numbers lie between two ends is told by what the ends are made of.
    ("Set.Icc 1 n", "ℕ"), ("Set.Icc 1 n.succ", "ℕ"), ("Set.Icc 0 n.pred", "ℕ"), ("Set.Ico 0 (n + k)", "ℕ"), ("Set.Icc 0 n !", "ℕ"),
    ("Set.Ioo (Nat.card s) k", "ℕ"), ("Set.Icc 1 s.card", "ℕ"), ("Set.Icc (n % 2) 5", "ℕ"), ("Set.Icc (n ^ 2) 90", "ℕ"),
    ("Set.Ioo 0 ⌊x⌋₊", "ℕ"), ("Set.Ioo 0 ⌊x⌋", "ℤ"), ("Set.Icc (-z) z", "ℤ"), ("Set.Icc (u n) (u k)", "ℕ"),
    ("Set.Icc 1 5", ""), ("Set.Ioo ↑n ↑k", ""), ("Set.Icc (g x) y", None), ("Set.Icc x y", None),  # None: real ones, [x, y]
])
def test_the_whole_numbers_between_two_ends(lean, of):
    writer = Writer(set(KINDS))
    writer.types = dict(KINDS)
    said = writer.write(read(lean))
    if of is None:
        assert said.startswith("[")
    elif of:
        assert said.startswith(rf"\{{t \in \mathbb{{{'N' if of == 'ℕ' else 'Z'}}} \mid ")
    else:
        assert r"\mathbb" not in said


@pytest.mark.parametrize("lean, written", [
    # Mathlib's `range` with the name cut short is the set of the numbers below n, where n can only be a number.
    ("k ∈ range (2 ^ n)", r"k \in \{t \in \mathbb{N} \mid t < 2^{n}\}"),
    ("s ∪ (range (2 * (n + 1)))", r"s \cup \{t \in \mathbb{N} \mid t < 2 \cdot (n + 1)\}"),
    ("k ∈ range u", r"k \in \operatorname{range}(u)"),  # the values of a function
    ("Fin (u n)", r"\operatorname{Fin}(u(n))"),
])
def test_the_numbers_below_another_one(lean, written):
    writer = Writer(set(KINDS))
    writer.types = dict(KINDS)
    assert writer.write(read(lean)) == written


def test_a_fact_that_a_function_is_given_is_told_where_the_dots_would_hide_something():
    """`xn h k` with h : 1 < a: nothing else in the formula tells which a is meant."""
    def written(lean, *facts, **says):
        writer = Writer({"xn", "f", "k", "a", "b", "i", "n", *facts, *says}, frozenset([*facts, *says]))
        writer.proved.update({name: read(text) for name, text in says.items()})
        return writer.write(read(lean)), writer.hidden
    assert written("xn h k = xn h' k", **{"h": "1 < a", "h'": "1 < b"})[0] == r"\mathit{xn}(1 < a, k) = \mathit{xn}(1 < b, k)"
    assert written("xn h a = 1", h="1 < a")[0] == r"\mathit{xn}(\cdots, a) = 1"  # here a stands beside it
    assert written("∀ (i : Fin n) (h : i < k), f h = 0")[0] == r"\forall i \in \{0, \ldots, n - 1\},\ i < k \to f(i < k) = 0"
    # What the dots stand for is kept, for the case that two different ones look the same.
    said, hidden = written("f k h = 1", "h")
    assert said == r"f(k, \cdots) = 1" and list(hidden) == [r"f(k, \cdots)"]


def test_what_has_no_letter_left_or_speaks_of_a_structure_stays_in_lean():
    writer = Writer({"a"})
    for lean in ("inst✝ = a", "f inst✝ = a"):
        with pytest.raises(Unread):
            writer.write(read(lean))
    everything = set("abcdefghijklmnopqrstuvwxyzαβγδεζηθικλμνξοπρστυφχψω") | {"i'", "j'", "i''"} | set("ABCDEFGHIJKLMNOPQRSTUVWXYZ")
    with pytest.raises(Unread):  # `own_letters` has nothing to call the i inside
        own_letters(read("∑ i ∈ Finset.range (i + 1), f i = b"), everything)


def test_a_comma_outside_the_brackets():
    from prooflens.formula import _comma_outside

    assert _comma_outside(r"\forall x \in s,\ p(x)") and _comma_outside("a, b")
    assert not _comma_outside("f(a, b)") and not _comma_outside(r"\{0, \ldots, n\}") and not _comma_outside(r"\langle a, b\rangle")


def test_a_formula_is_read_once_and_one_that_cannot_be_read_fails_each_time():
    assert read("a + b * c") is read("a + b * c")
    for _ in range(2):
        with pytest.raises(Unread, match="."):
            read("a + (b")


@pytest.mark.parametrize("lean, written", [
    # `ulift.symm` is no name: it is the inverse of what is called ulift.
    ("Homeomorph.ulift.symm x", r"\operatorname{symm}(\operatorname{Homeomorph.ulift}, x)"),
    ("homEquivRight.trans e", r"\operatorname{trans}(\operatorname{homEquivRight}, e)"),
    ("Iso.sumComm.symm.trans e", r"\operatorname{trans}(\operatorname{symm}(\operatorname{Iso.sumComm}), e)"),
    ("coyoneda.obj x", r"\operatorname{obj}(\operatorname{coyoneda}, x)"),
    ("volume.real s", r"\operatorname{real}(\operatorname{volume}, s)"),
    # These are names, each of one thing.
    ("Measure.real μ s", r"\operatorname{Measure.real}(\mu, s)"),
    ("Equiv.symm e", r"\operatorname{Equiv.symm}(e)"),
    ("unitInterval.symm x", r"\operatorname{unitInterval.symm}(x)"),
    ("pullback.fst f g", r"\operatorname{pullback.fst}(f, g)"),
])
def test_a_part_of_a_thing_of_the_library_is_not_shown_as_one_name(lean, written):
    assert latex(lean, {"x", "e", "s", "μ", "f", "g"}) == written


@pytest.mark.parametrize("lean, written", [
    ("IsChain (fun x1 x2 => x1 ≤ x2) s", r"\operatorname{IsChain}({\le}, s)"),
    ("Directed (fun x1 x2 => x1 ⊇ x2) f", r"\operatorname{Directed}({\supseteq}, f)"),
    ("(fun x1 x2 => x1 < x2) x y", "x < y"),
    ("Pairwise ((fun x1 x2 => x1 ≠ x2) on f)", r"\operatorname{Pairwise}(({\ne}) \mathbin{\text{on}} f)"),
    # Not the relation itself: turned round, or of something else than the two.
    ("IsChain (fun x1 x2 => x2 ≤ x1) s", r"\operatorname{IsChain}(x_{1} \mapsto (x_{2} \mapsto x_{2} \le x_{1}), s)"),
    ("IsChain (fun x1 x2 => x1 ≤ y) s", r"\operatorname{IsChain}(x_{1} \mapsto (x_{2} \mapsto x_{1} \le y), s)"),
    ("IsChain (fun x1 x2 => x1 ≤ x1) s", r"\operatorname{IsChain}(x_{1} \mapsto (x_{2} \mapsto x_{1} \le x_{1}), s)"),
    # The dot of a product by itself would tell nobody anything.
    ("kroneckerMap (fun x1 x2 => x1 * x2) A B", r"\operatorname{kroneckerMap}(x_{1} \mapsto (x_{2} \mapsto x_{1} \cdot x_{2}), A, B)"),
])
def test_a_relation_by_itself_is_shown_as_its_sign(lean, written):
    assert latex(lean, {"x", "y", "s", "f", "A", "B"}) == written
