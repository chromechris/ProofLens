"""What Lean's lines rule out: each check speaks where a sentence says something else than its
lines, and is silent for what only looks like it. The first cases are sentences that got through
on proofs the program had not been tuned on."""
import pytest

from prooflens import facts, names, signs


def said(text, lines, record=None):
    return facts.problem(text, lines, lines if record is None else record)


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
])
def test_what_only_looks_like_it_is_left_alone(text, lines):
    assert said(text, lines) == ""


def test_french_intervals_have_matching_brackets():
    for formula in (r"$]a, \infty[$", r"$[a, \infty[$", r"$]-\infty, b]$", r"$]-\infty, b[$", r"$x \in [a, b] \cup [c, \infty[$"):
        assert signs.unclosed(formula) == ""
    assert signs.unclosed(r"$f([a, \infty)$") and signs.unclosed("$[a, b$")


def test_structures_a_claim_needs_are_added():
    line = ("Given `R : Type`, `C : Type u`, `inst✝² : Category.{v, u} C`, `inst✝¹ : Preadditive C`, `inst' : Linear R C`, "
            "`M : Type w`, `inst : L.Structure M`. To prove: `r • f = f`.")
    assert names.unsaid_structures("Let $C$ be a category and $M$ a type.", line) == ["Preadditive C", "Linear R C", "L.Structure M"]
    assert names.unsaid_structures("Let $C$ be an additive, $R$-linear category and $M$ an $L$-structure.", line) == []
    assert names.unsaid_structures("Given `inst✝¹ : Preadditive C`, `inst' : Linear R C`, `inst : L.Structure M`", line) == []
