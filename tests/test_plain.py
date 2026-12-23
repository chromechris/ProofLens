"""Slips that leave a sentence true but hard to read, taken from the judged readings: what is put
right from Lean's lines, and what stays as it is because the lines do not settle it."""
import pytest

from prooflens import names, plain, signs
from prooflens.explain import _image


def fixed(text, line, lean_reader=False):
    done = plain.put_right(text, [line], line, lean_reader)
    assert plain.put_right(done, [line], line, lean_reader) == done  # a second time changes nothing
    return done


INVERSE = "Replaces the claim by `b * a⁻¹ ∈ s → a⁻¹⁻¹ * b⁻¹ ∈ s`"


@pytest.mark.parametrize("said", ["a^{-1^{-1}}", "a^{-1 \\cdot -1}", "a^{-1}{-1}", "a^{-1}^{-1}"])
def test_the_inverse_of_an_inverse(said):
    assert fixed(f"Then ${said} \\cdot b^{{-1}} \\in s$.", INVERSE) == "Then $(a^{-1})^{-1} \\cdot b^{-1} \\in s$."


def test_other_powers_stay():
    said = "Then $a^{-1^{-1}} = a^{-1 \\cdot -1}$."
    assert fixed(said, "The claim is `a ^ (-1) ^ (-1) = a ^ (-1 * -1)`") == said


def test_no_latex_in_quoted_code():
    assert fixed("It proves `(leftRel s) a^{-1} b^{-1}`.", "`(leftRel s) a⁻¹ b⁻¹`", True) == "It proves `(leftRel s) a⁻¹ b⁻¹`."
    assert fixed("The map `(\\mathcal{U}.f i) ≫ \\mathbb{1} Y`.", "`(𝒰.f i) ≫ 𝟙 Y`", True) == "The map `(𝒰.f i) ≫ 𝟙 Y`."
    # Two scripts of one letter: which is meant is not known.
    assert "\\mathcal{U}" in fixed("The map `\\mathcal{U}.f`.", "`𝒰.f`, `𝓤 α`", True)


LIE = "the claim becomes `f (x ⊗ₜ[R] n) = ⁅↑⟨x, hx⟩, ↑⟨n, hn⟩⁆`"


def test_lie_bracket_is_no_inner_product():
    assert fixed("It equals $\\langle x, n \\rangle$.", LIE) == "It equals $[x, n]$."
    assert fixed("It equals $\\langle \\langle x, \\text{hx} \\rangle, \\langle n, \\text{hn} \\rangle \\rangle$.", LIE) == "It equals $[x, n]$."
    learner = fixed("It is $\\langle \\uparrow \\langle x, \\text{hx} \\rangle, \\uparrow \\langle n, \\text{hn} \\rangle \\rangle$.", LIE, True)
    assert learner == "It is $[\\uparrow \\langle x, \\text{hx} \\rangle, \\uparrow \\langle n, \\text{hn} \\rangle]$."


def test_inner_products_and_other_pairs_stay():
    said = "It equals $\\langle x, n \\rangle$."
    assert fixed(said, "`⟪x, n⟫ = 0`") == said
    assert fixed(said, "`⟪x, n⟫ = ⁅x, n⁆`") == said
    assert fixed("It equals $\\langle n, x \\rangle$.", LIE) == "It equals $\\langle n, x \\rangle$."


def test_a_point_with_its_vector_beside_inner_products():
    line = "adds `(MDiffAt[s] fun m => ⟨b m, v m⟩) x`, `⟪v, w⟫ = ((g x) v) w`"
    said = "The map $m \\mapsto \\langle b(m), v(m) \\rangle$ and $\\langle v, w \\rangle$."
    assert fixed(said, line) == "The map $m \\mapsto (b(m), v(m))$ and $\\langle v, w \\rangle$."
    alone = "The map $m \\mapsto \\langle b(m), v(m) \\rangle$."
    assert fixed(alone, "`(MDiffAt[s] fun m => ⟨b m, v m⟩) x`") == alone


def test_a_function_with_its_value():
    line = "proves `(fun x => x + d) (a + c) = a + d + c`"
    assert fixed("The claim $(x + d)(a + c) = a + d + c$.", line) == "The claim $(x \\mapsto x + d)(a + c) = a + d + c$."
    product = "The claim $(x + d)(a + b) = 0$."
    assert fixed(product, line) == product
    assert fixed("Then $T \\bmod g$ is differentiable.", "`MDiffAt[s] (T% g) x`") == "Then $T\\% g$ is differentiable."
    assert fixed("Then $T \\bmod g$ is zero.", "`T % g = 0`") == "Then $T \\bmod g$ is zero."


@pytest.mark.parametrize("said, told", [
    ("\\text{Ioi}(a + d)", "(a + d, \\infty)"), ("\\text{Ioi } a", "(a, \\infty)"), ("\\operatorname{Iic}(b)", "(-\\infty, b]"),
    ("\\text{Ici} a", "[a, \\infty)")])
def test_rays(said, told):
    line = "`x ∈ Ioi (a + d)`, `Ioi a`, `Iic b`, `Ici a`"
    assert fixed(f"Let $x \\in {said}$.", line) == f"Let $x \\in {told}$."
    assert fixed(f"Let $x \\in {said}$.", line, True) == f"Let $x \\in {said}$."


def test_predicates_in_words():
    line = "`IsIso f → ∀ (i : I), IsIso (f i)`, `IsUnit (P.coeff 0)`, `¬IsUnit x`"
    assert fixed("The claim $\\operatorname{IsIso} f \\to \\forall i, \\operatorname{IsIso}(f(i))$.", line) \
        == "The claim $f \\text{ is an isomorphism} \\to \\forall i, f(i) \\text{ is an isomorphism}$."
    assert fixed("Then $\\operatorname{IsIso} (f i)$.", line) == "Then $f(i) \\text{ is an isomorphism}$."
    assert fixed("$\\text{Continuous } f \\to \\text{Monotone } f$", "`Continuous f → Monotone f`") \
        == "$f \\text{ is continuous} \\to f \\text{ is monotone}$"
    assert fixed("Suppose that $\\text{IsUnit}(x)$ holds.", line) == "Suppose that $x \\text{ is a unit}$."
    for kept in ("Here $\\neg \\operatorname{IsUnit}(x)$.", "Here $\\operatorname{IsOpen}(U)$."):
        assert fixed(kept, line) == kept
    learner = "The claim $\\text{IsIso } f$."
    assert fixed(learner, line, True) == learner


def test_parts_of_a_pair_just_made():
    line = "adds `eq : n * f ↑(m, s).2 = f (m, s).1`"
    for said in ("$n \\cdot f((m, s).2) = f(m, s).1$", "$n \\cdot f(m, s)_2 = f(m, s)_1$", "$n \\cdot f^{\\uparrow}(m, s)_2 = f(m, s)_1$"):
        assert fixed(said, line) == "$n \\cdot f(s) = f(m)$"
    assert fixed("$f(m, s)_1$", "`f (m, s) = 0`") == "$f(m, s)_1$"
    alone = "It adds $\\neg(i, k).2 = (j, k').2$."
    assert fixed(alone, "adds `h : ¬(i, k).2 = (j, k').2`") == alone
    entry = "The entry $A x(i, k).1 (j, l).1$."
    assert fixed(entry, "`(A) x (i, k).1 (j, l).1 = 0`") == entry
    choice = "It is $if (i, k).2 = j then x else 0$."
    assert fixed(choice, "`(if (i, k).2 = j then x else 0) = 0`") == choice
    step = "It changes $f(m, s).1$ to $f(m)$."
    assert fixed(step, "changes `f (m, s).1` to `f m`") == step


def test_short_exact():
    line = "the known fact `hS : S.ShortExact`"
    assert fixed("Since $S$ is exact, its image is also exact.", line) == "Since $S$ is short exact, its image is also short exact."
    assert fixed("Since $S$ is exact.", "`S.Exact`, `T.ShortExact`") == "Since $S$ is exact."


def test_once_differentiable_is_not_smooth():
    line = "adds `g_smooth : ContMDiff IB (IB.prod 𝓘(ℝ, F)) 1 (T% g)`, `h : ContDiff ℝ ∞ f`"
    assert fixed("There is a smooth map $g$, and $g$ is smooth.", line) \
        == "There is a continuously differentiable map $g$, and $g$ is continuously differentiable."
    assert fixed("There is a smooth map $f$.", line) == "There is a smooth map $f$."


def test_the_ideal_that_an_image_generates():
    line = "adds `this : Ideal.map (algebraMap R S) I = f.range`"
    assert fixed("The image of $I$ is the range of $f$.", line) == "The ideal generated by the image of $I$ is the range of $f$."
    for kept in ("The ideal generated by the image of $I$.", "The span of the image of $I$.", "The image of $J$."):
        assert fixed(kept, line) == kept
    assert fixed("The image of $I$.", line + " `Ideal.span (⇑f '' ↑I)`") == "The image of $I$."


GIVEN = "Given `C : Type u`, `inst' : Category C`, `X' Y' X Y : Complex C`, `a : X ⟶ Y`. To prove: `1 • a = a`."


def test_the_variables_of_the_theorem_and_not_their_twins():
    assert fixed("For $a : X' \\to Y'$ the identity holds.", GIVEN) == "For $a : X \\to Y$ the identity holds."
    both = "For $a : X \\to Y$, beside $X'$ and $Y'$, the identity holds."
    assert fixed(both, GIVEN) == both
    used = GIVEN.replace("`a : X ⟶ Y`", "`a : X ⟶ Y`, `h : X' ≅ X`")
    assert "X'" in fixed("For $a : X' \\to X$ it holds.", used)
    other = GIVEN.replace("`X' Y' X Y : Complex C`", "`X' Y' : C`, `X Y : Complex C`")
    assert "X'" in fixed("For $a : X' \\to Y'$ it holds.", other)


def test_an_image_under_a_map():
    assert _image("$\\uparrow f '' \\uparrow \\text{I.toIdeal}$") == "$\\uparrow f(\\uparrow \\text{I.toIdeal})$"
    assert _image("$(x \\mapsto x + d) '' \\text{Ioi } a$") == "$(x \\mapsto x + d)(\\text{Ioi } a)$"
    assert _image("$(x \\mapsto x + d) '' \\text{Ioi} a$") == "$(x \\mapsto x + d)(\\text{Ioi} a)$"
    assert _image("$f '' s$") == "$f(s)$"


@pytest.mark.parametrize("lean, words", [
    ("Module.FaithfullyFlat R S", "$S$ is faithfully flat over $R$"),
    ("∀ x ∈ uIoo a b, DifferentiableAt ℝ f x", "$f$ is differentiable at $x$ for every $x$ between $a$ and $b$"),
    ("∀ x ∈ Ioo a b, f' x ≤ 0", "$f'(x) \\le 0$ for every $x \\in (a, b)$"),
    ("(i : I) → Abelian (D i)", "$D(i)$ is abelian for every $i \\in I$"),
    ("CharP (R ⧸ I) p", "$R / I$ has characteristic $p$"),
    ("ξ a ⟂ₘ η a", "$\\xi(a)$ and $\\eta(a)$ are mutually singular"),
    ("∀ (j j' : J) (φ : j ⟶ j'), Mono (Y.map φ)", ""), ("Fact κ.IsRegular", ""), ("Module.Finite R (f (g x))", "")])
def test_conditions_in_words(lean, words):
    assert signs.in_words(lean) == words


def test_a_condition_already_told_is_not_added():
    line = "Given `inst' : Module.FaithfullyFlat R S`, `h : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x`. To prove: `I.FG`."
    facts = {"inst'", "h"}
    said = "Let $S$ be a faithfully flat $R$-algebra and let $f$ have a derivative on $(a, b)$."
    assert names.unsaid(said, line, facts) == []
    assert len(names.unsaid("Let $S$ be an $R$-algebra and $f$ a function.", line, facts)) == 2
    two = line.replace("To prove", "`inst'' : Module.FaithfullyFlat S T`. To prove")
    assert "Module.FaithfullyFlat R S" in names.unsaid(said, two, facts)


def test_a_raised_one_is_no_variable():
    line = "Given `a b : α`, `h : a⁻¹⁻¹ = b`. To prove: `b = a⁻¹⁻¹`."
    assert names.unsaid("Let $(a^{-1})^{-1} = b$.", line, {"h"}) == []
    assert names.unsaid("Let $b$ be given.", line, {"h"}) == ["a⁻¹⁻¹ = b"]
