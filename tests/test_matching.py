"""Whether the formulas of a sentence are those of Lean's lines (`matching`), and the rules built on it."""
import pytest

from prooflens import matching, openings
from prooflens.matching import Lines, flat, form, nearest, strange


def none(code):
    return None


@pytest.mark.parametrize("latex, lean", [
    # spaces, signs of multiplication, casts, namespaces and needless brackets are only a matter of writing
    (r"\sum_{i \in \text{range } m} (x \cdot y)^i", "∑ i ∈ Finset.range m, (x * y) ^ i"),
    (r"\operatorname{center\_equiv\_rootsOfUnity}(g)", "center_equiv_rootsOfUnity g"),
    (r"\{x \in s \mid x \le 2\}", "{x ∈ s | x ≤ 2}"),
    (r"f(x+1, y) = 0", "f (x + 1) y = 0"),
    (r"\forall \epsilon > 0, \exists \delta > 0, |x - y| < \delta", "∀ ε > 0, ∃ δ > 0, |x - y| < δ"),
    (r"\epsilon / (2P) \cdot P", "ε / (2 * P) * P"),
    (r"xy^2", "x * y ^ 2"),
    (r"mk(a\ i) \neq mk(\prod_{x \in s} a\ x)", "mk (a i) ≠ mk (∏ x ∈ s, a x)"),
    (r"\exists x \text{ such that } P(x)", "∃ x, P x"),
    (r"f \colon X \to Y", "f : X → Y"),
    (r"x \in \alpha", "x : α"),
    (r"\neg\, a = b", "¬a = b"),
    (r"A \cdot x = b \cdot B", "A *ᵥ x = b ᵥ* B"),
    (r"x \cdot y + v", "x ⬝ᵥ y +ᵥ v"),
    (r"k + t + 1", "k + (t + 1)"),
    (r"(n : \mathbb{R}) \le x", "(n : ℝ) ≤ x"),
    # fractions, powers, roots
    (r"\frac{a+b}{2}", "(a + b) / 2"),
    (r"a^{m+n}", "a ^ (m + n)"),
    (r"(n_0(k\log_{n_0}(n) + 1))^{1/k}", "(↑n₀ * (↑k * Real.logb ↑n₀ ↑n + 1)) ^ (↑k)⁻¹"),
    (r"c \cdot (\epsilon / 2)^{-d}", "c * (ε / 2)⁻¹ ^ d"),
    (r"\operatorname{fib}(n + 2)", "fib (n + 1 + 1)"),
    (r"\frac{(k + t)!}{t!} r", "(k + t)! / t ! * r"),
    (r"\cos^2 x + \sin^{2}(2x) = 1", "Real.cos x ^ 2 + Real.sin (2 * x) ^ 2 = 1"),
    # sets and intervals
    (r"[x, y) \subseteq u", "Set.Ico x y ⊆ u"),
    (r"[x, y[ \subseteq u", "Set.Ico x y ⊆ u"),
    (r"(-\infty, a]", "Set.Iic a"),
    (r"]a, \infty[", "Set.Ioi a"),
    (r"\text{Icc}(a, b)", "Set.Icc a b"),
    (r"u \cap (s \cap (x, \infty)) = \emptyset", "u ∩ (s ∩ Ioi x) = ∅"),
    (r"A^{\text{comp}} \subseteq K", "Aᶜ ⊆ K"),
    (r"A^c \subseteq K", "Aᶜ ⊆ K"),
    # names and what belongs to them
    (r"p1 \in (cs \ i').tail.toSet", "p1 ∈ (cs i').tail.toSet"),
    (r"\text{hy} : y \in \text{Metric}.closedBall \ 0 \ 1", "hy : y ∈ Metric.closedBall 0 1"),
    (r"p_{i+j} = 0", "p.coeff (i + j) = 0"),
    (r"F(X) = Y", "F.obj X = Y"),
    (r"f(n+1) = x", "f n.succ = x"),
    (r"\operatorname{single}(k, 1) \le d", "Pi.single k 1 ≤ d"),
    # kinds of letters, stars, signs that LaTeX has several commands for
    (r"\mathcal{U} \in \mathfrak{F}", "𝒰 ∈ 𝔉"),
    (r"\|(x^* x)_1\| + \lVert y \rVert", "‖(x⋆ * x).toProd.1‖ + ‖y‖ₑ"),
    (r"^* U \cdot U = 1", "U⋆ * U = 1"),
    (r"U^* U = 1", "star U * U = 1"),
    (r"x \otimes_R y", "x ⊗ₜ[R] y"),
    (r"E \to L[\mathbb{k}] F", "E →L[𝕜] F"),
    (r"f^k(x) \in s", "f^[k] x ∈ s"),
    (r"g +^v I", "g +ᵥ I"),
    (r"\pi(g(i)) \in t", "(π ∘ g) i ∈ t"),
    (r"\lambda x \mapsto x + 1", "fun x => x + 1"),
    (r"x \mapsto x + 1", "fun x ↦ x + 1"),
    (r"\text{fun } x \Rightarrow x + 1", "fun x => x + 1"),
])
def test_what_is_only_a_matter_of_writing_makes_no_difference(latex, lean):
    assert flat(form(latex)) == flat(form(lean, lean=True))


@pytest.mark.parametrize("latex, lean", [
    (r"v'(p_x) \cdot c^x", "v (p.coeff x) * c ^ x"),  # another function
    (r"s \cap [x, x]", "s ∩ Ioi x"),
    (r"[x, y] \subseteq u", "Ico x y ⊆ u"),
    (r"x \le y", "x < y"),
    (r"x \in s", "x ∉ s"),
    (r"a \subseteq b", "a ∈ b"),
    (r"x_1 + x_2", "x₁ + x₁"),
    (r"\sum_{i} f(i)", "∏ i, f i"),
    (r"x^2 y", "x * y ^ 2"),
    (r"f(x) + 1", "f x - 1"),
    (r"\mathbb{R}", "R"),
    (r"\operatorname{single}(1) \le d", "Pi.single k 1 ≤ d"),
])
def test_another_formula_is_another(latex, lean):
    assert not Lines([lean], none).have(form(latex))


@pytest.mark.parametrize("latex, lean, how", [
    (r"y \ge x", "x ≤ y", "yes"),
    (r"\sqrt{2} \notin s", "¬√2 ∈ s", "yes"),
    (r"a \neq b", "¬a = b", "yes"),
    (r"\mu(\{x \mid x \in s \land \forall m \ge n, f(m) = x\}) \neq 0", "¬μ {x | x ∈ s ∧ ∀ m ≥ n, f m = x} = 0", "yes"),
    # a piece of a longer formula, a letter that the formula brings in itself
    (r"0 < \delta", "∀ ε > 0, ∃ δ, 0 < δ ∧ δ < ε", "yes"),
    (r"\sum_{k \in T} g(k)", "a = ∑ i ∈ T, g i", "yes"),
    (r"mk(\prod_{x \in s} a(x)) < mk(a(i))", "mk (∏ i ∈ s, a i) < mk (a i)", "yes"),
    (r"\sum_{k \in T} g(i)", "a = ∑ i ∈ T, g i", ""),
    (r"\forall X, F(X) = 0", "∀ (X : C), F.obj X = 0", "yes"),
    # the first arguments of a name may be left out, one that is no space may not
    (r"\operatorname{valuation}(x) \le 1", "(valuation K) x ≤ 1", "yes"),
    (r"\operatorname{support}(x) \subseteq s", "x.support ⊆ s", "yes"),
    (r"\binom{n+1}{k} = 1", "(n + 1).choose k = 1", "yes"),
    (r"\overline{s} \subseteq t", "closure s ⊆ t", "yes"),
    # what a bracket changes: a factor under the bar or beside it
    (r"2 / (n \cdot \sqrt{\log N}) \le 2", "2 / ↑n * √(Real.log ↑N) ≤ 2", "brackets"),
    (r"\frac{2}{n} \sqrt{\log N} \le 2", "2 / ↑n * √(Real.log ↑N) ≤ 2", "yes"),
])
def test_whether_the_lines_have_a_formula(latex, lean, how):
    said = form(latex)
    lines = Lines([lean], none)
    assert (lines.have(said) or lines.have(matching._turned(said))) == how


NAMES = {"f", "g", "h", "n", "x", "y", "a", "b", "c", "s", "α", "μ"}
WRITE = openings.writer(set(), NAMES, NAMES, {"f : ℕ → α → ℝ≥0∞", "g : α → ℝ", "h : ℝ → ℝ", "s : Set α", "μ : Measure α"})


def test_what_a_step_gives_under_a_name_is_known_with_the_name_and_without():
    lines = Lines(["h : a ≤ b", "x y : ℝ", "s : Set α", "f : ℕ → ℝ := fun n => 2 * n"], none)
    for said in (r"a \le b", r"x \in \mathbb{R}", r"y \in \mathbb{R}", r"s \subseteq \alpha", r"f(n) = 2n", r"f = n \mapsto 2n"):
        assert lines.have(form(said)) == "yes", said
    assert not lines.have(form(r"z \in \mathbb{R}"))


def test_the_words_of_fixed_code_for_a_formula_count_as_the_formula():
    write = openings.writer({"h : s ∪ t = Set.univ"}, {"s", "t", "α", "h"}, {"s", "t", "α"}, {"s t : Set α"})
    said = form(r"s \cup t = \alpha")
    assert not Lines(["s ∪ t = Set.univ"], none).have(said)
    assert Lines(["s ∪ t = Set.univ"], write).have(said) == "yes"
    assert write("s ∪ (") is None  # what cannot be read is left out


def test_what_a_named_lemma_states_may_be_said_of_the_things_at_hand():
    lines = Lines(["d = 3"], none, ["∀ (n : ℕ), n.choose n = 1", "∀ {G : Type u_1} [inst : AddCommGroup G] (a b c : G), a - b - c = a - c - b",
                                    "∀ {α : Type u_1} [inst : Preorder α] {a b : α}, a < b → a ≤ b"])
    assert lines.have(form(r"\binom{d}{d} = 1")) == "yes"
    assert lines.have(form("x - y - z = x - z - y")) == "yes"
    assert not lines.have(form(r"\binom{d}{k} = 1"))
    assert not lines.have(form("x - y - z = x - y - y"))
    assert not lines.have(form(r"p \le q"))  # `a ≤ b` alone: anything would fit that


def test_a_formula_that_says_several_things_is_looked_up_thing_by_thing():
    lines = Lines(["hN : N ≤ j", "hk : N ≤ k", "0 < r", "r < 1", "P ∧ Q x"], none)
    assert not strange(r"For all $j, k \ge N$ and $0 < r < 1$ we have $P$ and $Q(x)$.", lines)
    assert strange(r"For all $j, m \ge N$ this holds.", lines) == [(r"j, m \ge N", "")]
    assert strange(r"Now $0 < r < 2$ and $r < 1$.", lines) == [("0 < r < 2", "")]


def test_two_statements_that_are_said_to_be_equivalent_are_looked_up_one_by_one():
    lines = Lines(["a ≤ b", "c < d"], none)
    assert not strange(r"Thus $a \le b \iff c < d$.", lines)
    assert strange(r"Thus $a \le b \iff c > d$.", lines) == [(r"a \le b \iff c > d", "")]


def test_a_formula_is_not_found_inside_a_longer_name():
    # Without brackets and dots the letters are there: those of eval f in aeval f, those of 0 = … ∘ s in 0 = … ∘ s.symm.
    lines = Lines(["(A *ᵥ (f U • x) ∘ ⇑s) ∘ ⇑s.symm = 0", "g = aeval f", "closure s ⊆ t"], none)
    wrong = r"(A \cdot (f(U) \cdot x) \circ s) \circ s = 0"
    assert strange(f"So ${wrong}$.", lines) == [(wrong, "")]
    assert strange(r"This is $\operatorname{eval}(f)$.", lines) == [(r"\operatorname{eval}(f)", "")]
    assert not strange(r"This is $g = \operatorname{aeval}(f)$, and $(A \cdot (f(U) \cdot x) \circ s) \circ s.\text{symm} = 0$, "
                       r"with $\overline{s} \subseteq t$.", lines)
    lines = Lines(["n = s.card", "f.symm (x + y) = z", "∀ j ≥ N, dist (f j) x < ε", "closure s ∩ t = ∅", "(ConcreteCategory.hom g) z = a"], none)
    for wrong in ("n = s", r"s \cap t = \emptyset"):
        assert strange(f"So ${wrong}$.", lines) == [(wrong, "")]
    assert not strange(r"So $n = |s|$, $x + y$ and $\overline{s} \cap t = \emptyset$ are known, for all $j \ge N$, and $g(z) = a$.",
                       Lines([*lines.texts, "|s| = n"], none))


@pytest.mark.parametrize("lean, latex", [
    ("x ≤ y + 1", r"x \le y"),
    ("x ≤ y + 1", r"y \ge x"),
    ("x = (a + b) ^ 2", "x = a + b"),
    ("c * (a + b) = d", "a + b = d"),
    ("-a = b", "a = b"),
    ("n ! = 0", "n = 0"),
    ("x ∈ (s ∪ t) \\ u", r"x \in s \cup t"),
    ("b ≥ (a + c) / d", r"b \ge a + c"),
    ("∀ x ∈ s, f x ≤ g x + 1", r"\forall x \in s, f(x) \le g(x)"),
    ("∀ x ∈ s, f x ≤ g x + 1", r"\forall y \in s, f(y) \le g(y)"),  # with a letter of its own
    ("∑ i ∈ s, f i = (∑ i ∈ s, g i) / c", r"\sum_{i \in s} f(i) = \sum_{i \in s} g(i)"),
    ("∑ i ∈ s, f i = (∑ i ∈ s, g i) / c", r"\sum_{j \in s} f(j) = \sum_{j \in s} g(j)"),
])
def test_a_statement_is_not_found_in_one_that_goes_on(lean, latex):
    """`x ≤ y` is not known where `x ≤ y + 1` is."""
    assert strange(f"So ${latex}$.", Lines([lean], none)) == [(latex, "")]


def test_a_statement_that_ends_where_it_ends_in_lean_is_found():
    lines = Lines(["x ≤ y + 1", "c * (a + b) = d ∧ e = k", "∀ x ∈ s, f x ≤ g x + 1", "(p = q) ↔ r = t"], none)
    assert not strange(r"So $x \le y + 1$, $y + 1 \ge x$, $c(a + b) = d$, $e = k$, $p = q$ and $r = t$.", lines)
    assert not strange(r"Here $c(a + b)$ and $\forall z \in s, f(z) \le g(z) + 1$; so $f(x) \le g(x) + 1$.", lines)


INTEGRALS = ["⨍⁻ (x : α), f n x ∂μ ≤ 1", "(∫⁻ (x : α), f n x ∂μ) / μ Set.univ ≤ b", "∫ x in s, g x ∂μ = c", "∫ (y : ℝ) in a..b, h y = 0"]


@pytest.mark.parametrize("latex", [
    r"\fint_{\alpha} f_n(x) \, d\mu(x) \le 1", r"\fint f_n \, d\mu \le 1", r"⨍_{\alpha} f_n \, \mathrm{d}\mu \le 1", r"1 \ge \fint_{\alpha} f(n, x) \, d\mu(x)",
    r"\frac{\int_{\alpha} f_n(x) \, d\mu(x)}{\mu(\alpha)} \le b", r"\int_{\alpha} f_n \, d\mu", r"\int f_n(x) \, d\mu(x)",
    r"\int_s g(x) \, d\mu(x) = c", r"\int_{s} g \, d\mu = c", r"\int_a^b h(y) \, dy = 0", r"\int_{a}^{b} h \, dy = 0",
])
def test_an_integral_may_be_written_as_on_paper(latex):
    assert not strange(f"So ${latex}$.", Lines(INTEGRALS, WRITE))


@pytest.mark.parametrize("latex", [
    r"\int_{\alpha} f_n(x) \, d\mu(x) \le 1", r"\int f_n \, d\mu \le 1",  # the integral for the average
    r"\int_{\alpha} f_n(x) \, d\mu(x) \le b", r"b \ge \int_{\alpha} f_n(x) \, d\mu(x)", r"\int f_n \, d\mu \le b",  # what is divided is left out
    r"\fint f_n \, d\mu \le b", r"\fint_s g \, d\mu = c",
    r"\int_{\alpha} g(x) \, d\mu(x) = c", r"\int g \, d\mu = c", r"\int g(x) \, d\mu(x) = c",  # over another set, over all
    r"\int_b^a h(y) \, dy = 0", r"\int h(y) \, dy = 0",
])
def test_another_integral_is_another(latex):
    assert strange(f"So ${latex}$.", Lines(INTEGRALS, WRITE)) == [(latex, "")]


def test_names_and_short_terms_are_no_formulas():
    lines = Lines(["a = b"], none)
    assert not strange(r"Let $x$ and $y'$ be in $L^p$, with $n$ from $f$.", lines)
    assert not strange(r"As $0 < 1$ and $2 \neq 0$, we are done.", lines)
    assert strange(r"Then $x = y$.", lines) == [("x = y", "")]


def test_the_nearest_formula_is_named():
    codes = ["h : 0 < n", "v (p.coeff x) * c ^ x ≤ gaussNorm v c p", "x : ℕ"]
    assert nearest(r"v'(p_x) c^x \le \operatorname{gaussNorm}(p)", codes) == codes[1]
    assert nearest(r"\int_0^1 f \, d\mu = 7", codes) == ""
