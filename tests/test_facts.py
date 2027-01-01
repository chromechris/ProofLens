"""What Lean's lines rule out: each check speaks where a sentence says something else than its
lines, and is silent for what only looks like it. The first cases are sentences that got through
on proofs the program had not been tuned on."""
import pytest

from prooflens import facts, names, signs


def said(text, lines, record=None):
    return facts.problem(text, lines, lines if record is None else record) or facts.average(text, lines)


@pytest.mark.parametrize("text, lines, word", [
    (r"the interval $[a, \infty)$", "`BijOn (fun x => x + d) (Ioi a) (Ioi (a + d))`", "Ioi"),
    (r"the interval $[a + d, \infty)$", "`x' ∈ Ioi (a + d)`", "Ioi"),
    (r"the image of $(-\infty, a]$", "`a + d + c ∈ (fun x => x + d) '' Ioi a`", "Ioi"),
    (r"for $x$ in $(-\infty, b)$", "`x ∈ Iic b`", "Iic"),
    (r"$\sum_{x \in s} \prod_{i=1}^1 (z - x) \cdot (z - x) = 0$", "`∑ x ∈ s, Pi.single z 1 x • (z - x) = 0`", "Pi.single"),
    (r"$(r + s) \circ f = r \circ f + s \circ f$", "`(r + s) • f = r • f + s • f`", "scalar"),
    (r"the module $S \otimes_R R/I$ is finite", "`Module.Finite S (S ⊗[R] ↥I)`", "quotient"),
    ("equal to the measure with density $g x$ for all $x$ in $X$", "`∀ᵐ x ∂κ, (κ†μ) x = μ.withDensity (g x)`", "almost every"),
    (r"$\forall x, f(x) = g(x)$", "`∀ᵐ x ∂μ, f x = g x`", "almost every"),
    ("Let $G$ be a monoid with decidable equality", "`inst✝¹ : Mul G`, `inst' : DecidableEq G`", "only a multiplication"),
    ("the set of parts of the subgraph is non-empty", "`this : Nonempty (Fin r ↪ ↥K.parts)`", "injective map exists"),
    (r"the interval $[x, y]$ lies in $u$", "`hy : Set.Ico x y ⊆ u`", "half-open"),
    (r"for $t \in (0, 1)$", "`t ∈ Set.Icc 0 1`", "closed"),
    ("the closed interval lies in $u$", "`Ioo x y ⊆ u`", "speaks of a closed interval"),
    (r"for every $n$ in the filter, $f_n$ is summable", "`∀ᶠ n in F, Summable (f n)`", "eventually"),
    (r"$\forall n, f(n) = 0$", "`∀ᶠ (n : ℕ) in atTop, f n = 0`", "eventually"),
    ("the integral of $f_n$ is at most 1", "`⨍⁻ (x : α), f n x ∂μ ≤ 1`", "average"),
    (r"it remains to show that $\int f_n \, d\mu \le 1$", "`⨍⁻ (x : α), f n x ∂μ ≤ 1`", "average"),
])
def test_what_the_lines_rule_out_is_noticed(text, lines, word):
    assert word in said(text, lines)


@pytest.mark.parametrize("text, lines", [
    (r"the interval $(a, \infty)$ and $]a, \infty[$", "`Ioi a`"),
    (r"the interval $[a, \infty)$", "`x ∈ Ici a`"),
    (r"on $[a, \infty)$ and $(a, \infty)$", "`Ici a`, `Ioi a`"),
    (r"so $x \in [a, \infty)$", "`a ≤ x`"),                                    # the lines name no ray
    (r"$x \in [0, \infty)$", "`x ∈ Ioi a`, `f : X → ℝ≥0∞`, `y < ⊤`"),          # another thing may be meant
    (r"$\prod_{i} f(i) = 1$", "`∏ i, f i = 1`"),
    (r"$\prod_{i} f(i) = 1$", "`Finset.prod s f = 1`"),
    (r"$\prod_i X_i$", "`(i : ι) → X i`"),
    (r"$r \cdot (g \circ f)$", "`r • f ≫ g`"),
    (r"an angle of $90^\circ$", "`r • f = 0`"),
    (r"$R/I$ is a field", "`IsField (R ⧸ I)`"),
    (r"$a/b < 1$", "`a / b < 1`"),
    ("for almost every $x$, $f(x) = g(x)$", "`∀ᵐ x ∂μ, f x = g x`"),
    ("for all $n$, the function $f_n$ is measurable", "`∀ n, Measurable (f n)`, `∀ᵐ x ∂μ, f n x = 0`"),
    ("Let $G$ be a monoid", "`inst✝ : Monoid G`"),
    ("Let $G$ be a group", "`inst✝ : Mul G`, `inst' : IsLeftCancelMul G`, `inst : CommGroup G`"),
    ("there is an injective map, so the set of these is non-empty", "`Nonempty (Fin r ↪ ↥K.parts)`"),
    ("the set $s$ is non-empty", "`s.Nonempty`, `Nonempty (Fin r ↪ α)`"),
    (r"the interval $[x, y)$, and the closed interval $[x, z]$", "`Ico x y ⊆ Icc x z`"),
    (r"for $t \in [0, 1]$", "`x ∈ Set.Ioo a b`"),                               # another interval
    (r"the half-open interval lies in $u$", "`Ico x y ⊆ u`"),
    (r"the point $(x, y)$", "`(x, y) ∈ s`, `x ∈ Icc a b`"),
    ("eventually, that is for all large enough $n$, $f(n) = 0$", "`∀ᶠ (n : ℕ) in atTop, f n = 0`"),
    ("for all $n$, $g(n) = 0$", "`∀ᶠ n in atTop, f n = 0`, `∀ n, g n = 0`"),
    ("for all $m$, $g(m) = 0$", "`∀ᶠ n in atTop, f n = 0`"),
    ("the average of $f_n$, its integral divided by the measure of the space, is at most 1", "`⨍⁻ (x : α), f n x ∂μ ≤ 1`"),
    ("the integral of $f_n$ is at most $b$", "`⨍⁻ (x : α), f n x ∂μ ≤ 1`, `∫⁻ (x : α), f n x ∂μ ≤ b`"),
    ("the ring is integral over $R$", "`Algebra.IsIntegral R S`"),
])
def test_what_only_looks_like_it_is_left_alone(text, lines):
    assert said(text, lines) == ""


def test_an_average_is_told_apart_from_an_integral_among_the_facts_known():
    """In the proof this was found in, a fact on the integral itself was known where the step spoke of the average."""
    from types import SimpleNamespace
    from prooflens.explain import _against_the_record

    line = "[step: exact lintegral_mono (hf _)] Finishes the proof of `⨍⁻ (x : α), f n x ∂μ ≤ 1`; the step names the known fact `hf : f n ≤ 1`."
    sh = SimpleNamespace(shown=[line], text=line, known=lambda lines: "Given `h : r ≤ ∫⁻ (a : α), f n a ∂μ`. To prove: `⨍⁻ (x : α), f n x ∂μ ≤ 1`.")
    (why,) = _against_the_record(sh, [1], "Since $f_n \\le 1$, the integral of $f_n$ is at most $1$.")
    assert "an average" in why
    assert _against_the_record(sh, [1], "Since $f_n \\le 1$, the average of $f_n$ is at most $1$.") == []


@pytest.mark.parametrize("text, lines, word", [
    ("this rewrites the division as a multiplication by an inverse",
     "Replaces the claim `(↑n)⁻¹ * s ≤ 1` by `s / ↑n ≤ 1` (a backward step).", "becomes a division"),
    ("we turn the product with the inverse into a quotient",
     "Replaces the claim `s / ↑n ≤ 1` by `(↑n)⁻¹ * s ≤ 1` (a backward step).", "a division becomes"),
    ("converting natural number multiplication to real multiplication",
     "Replaces the claim `s ≤ ↑n * r` by `s ≤ n • r` (a backward step).", "a product becomes a multiple"),
    ("the difference is rewritten as a sum",
     "Changes the known fact `h` from `a + -b = 0` to `a - b = 0`; replaces the claim `a + -b = 0` by `a - b = 0`.", "a sum with a negative"),
])
def test_a_rewriting_told_the_wrong_way_round_is_noticed(text, lines, word):
    assert word in said(text, lines)


@pytest.mark.parametrize("text, lines", [
    ("this rewrites the division as a multiplication by an inverse", "Replaces the claim `s / ↑n ≤ 1` by `(↑n)⁻¹ * s ≤ 1` (a backward step)."),
    ("converting natural number multiplication to real multiplication", "Replaces the claim `s ≤ n • r` by `s ≤ ↑n * r` (a backward step)."),
    # There and back in two steps of one sentence: which of them it means cannot be told.
    ("this rewrites the division as a multiplication by an inverse",
     "Replaces the claim `s / n ≤ 1` by `n⁻¹ * s ≤ 1`. Replaces the claim `n⁻¹ * s ≤ 1` by `s / n ≤ 1`."),
    ("the division algorithm and multiplication of polynomials", "Replaces the claim `n⁻¹ * s ≤ 1` by `s / n ≤ 1`."),
    ("the inequality is multiplied by $n$, which removes the division", "Replaces the claim `n⁻¹ * s ≤ 1` by `s / n ≤ 1`."),
])
def test_a_rewriting_told_the_right_way_round_is_left_alone(text, lines):
    assert said(text, lines) == ""


def test_french_intervals_have_matching_brackets():
    for formula in (r"$]a, \infty[$", r"$[a, \infty[$", r"$]-\infty, b]$", r"$]-\infty, b[$", r"$x \in [a, b] \cup [c, \infty[$"):
        assert signs.unclosed(formula) == ""
    assert signs.unclosed(r"$f([a, \infty)$") and signs.unclosed("$[a, b$")
