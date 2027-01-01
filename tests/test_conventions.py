"""What a reader is told about the values Lean gives where a formula on paper has none."""
import os
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from prooflens import conventions, export, render
from handmade import _document, goal

ROOT = Path(__file__).resolve().parent.parent
PACKAGES = ROOT / "mathlib-workspace" / ".lake" / "packages"


def notes(target, *hyps, statement=""):
    goal = {"target": target, "hyps": [{"name": n, "type": k} for n, k in hyps]}
    node = SimpleNamespace(goals_before=[goal], goals_after=[])
    return " ".join(conventions.notes(SimpleNamespace(root=SimpleNamespace(walk=lambda: [node]), statement=statement, pieces=False)))


@pytest.mark.parametrize("target, hyps, words", [
    ("deriv f x = 0", [("f", "ℝ → ℝ")], "not differentiable"),
    ("∑' n, f n = 0", [], "does not converge"),
    ("∫ x, f x ∂μ = 0", [], "not integrable"),
    ("⨍ x, f x ∂μ = 0", [], "not integrable"),
    ("√x = 0", [], "square root of a negative"),
    ("a / b = c", [("b", "ℝ")], "x / 0 = 0"),
    ("a / b = c", [("b", "ℝ≥0∞")], r"x / 0 = \infty"),
    ("a - b = c", [("b", "ℝ≥0∞")], "a difference stops at $0$"),
    ("Real.log x = 0", [("x", "ℝ")], r"\log |x|"),
    ("⨆ i, f i = 0", [("f", "ι → ℝ")], "a supremum or an infimum is $0$"),
    ("⨆ i ∈ s, f i = 0", [("f", "ι → ℝ")], "as soon as some $x$ is not in $S$"),
    ("Nat.card G = 0", [], "infinite $A$ is $0$"),
    ("x ^ y = 1", [("x", "ℝ"), ("y", "ℝ")], "real power of a negative number"),
    ("f (i + 1) = f i", [("i", "Fin n")], "modulo $n$"),
    ("f (i - j) = 0", [("i", "Fin n"), ("j", "Fin n")], "the difference $i - j$ of two of them are taken modulo $n$"),
    ("a /\n      b = c", [("b", "ℝ")], "x / 0 = 0"),  # Lean breaks a long line where it likes
    ("‖x‖ₑ = ENNReal.ofReal ‖x‖", [], "three signs for a norm"),
    ("(‖x‖₊ : ℝ) ≤ ‖y‖", [], "three signs for a norm"),
    ("Tendsto (fun x => f x) (𝓝 a) (𝓝 b)", [], "allows the argument to be $a$ itself"),
    ("n = n", [("n", "ℕ")], "begin with $0$"),
    ("⨆ a, f a = b", [("inst", "ConditionallyCompleteLinearOrder γ"), ("f", "β → γ")], "that of the empty set"),
    ("P⁻[X | m] = 0", [], "conditional expectation"),
    ("s ≤ t", [("s", "TopologicalSpace X"), ("t", "TopologicalSpace X")], "means finer"),
    ("0 ≤ f z", [("f", "ℂ → ℂ"), ("z", "ℂ")], "imaginary parts are equal"),
    ("c ≤ z", [("c", "ℂ"), ("z", "ℂ")], "imaginary parts are equal"),
])
def test_a_convention_is_told_where_a_formula_meets_it(target, hyps, words):
    assert words in notes(target, *hyps)


@pytest.mark.parametrize("target, hyps", [
    ("a * b = c", [("a", "G")]),
    ("a⁻¹ = b", [("a", "G"), ("inst", "Group G")]),  # in a group every inverse exists
    ("f ⁻¹' s = t", [("f", "ℝ → ℝ")]),
    ("x / 2 = y", [("x", "ℝ")]),  # plainly not by 0
    ("∫⁻ x, f x ∂μ = 0", []),  # an integral that always exists
    ("HasDerivAt f a x", []),
    ("Tendsto f atTop (𝓝 b)", []),
    ("‖z‖ ≤ 1", [("z", "ℂ")]),
    ("‖x‖₊ ≤ ‖y‖₊", []),  # one of Lean's three signs for a norm, and none that it could be taken for
    ("s ≤ t", [("s", "Set X"), ("t", "Set X"), ("inst", "TopologicalSpace X")]),
    ("↑i + 1 = m", [("i", "Fin k")]),  # a sum of natural numbers
])
def test_no_convention_is_told_where_none_is_met(target, hyps):
    assert notes(target, *hyps) == ""


@pytest.mark.parametrize("target", ["A⁻¹ = B", "(Aᵀ)⁻¹ * A⁻¹ = B"])
def test_the_inverse_of_a_matrix_is_no_division_in_a_field(target):
    said = notes(target, ("A", "Matrix n n ℝ"), ("B", "Matrix n n ℝ"))
    assert "is the zero matrix if $A$ is not invertible" in said and "in every field" not in said


REAL, INFINITE, COMPLEX = "A real power of a negative number", r"$0^y = \infty$ and $\infty^y = 0$", "A power with a complex exponent"


@pytest.mark.parametrize("target, hyps, told", [
    ("x ^ y = 1", [("x", "ℝ"), ("y", "ℝ")], {REAL}),
    ("x ^ (1 / 2) = y", [("x", "ℝ"), ("y", "ℝ")], {REAL}),
    ("(1 + ‖z‖ ^ 2) ^ (-1 / 2) = y", [("z", "ℂ"), ("y", "ℝ")], {REAL}),  # the norm is a real number
    ("a ^ p = b", [("a", "ℝ≥0∞"), ("b", "ℝ≥0∞"), ("p", "ℝ")], {REAL, INFINITE}),  # 0 ^ p = ∞ for p < 0
    ("↑x ^ (s - 1) = 0", [("x", "ℝ"), ("s", "ℂ")], {COMPLEX}),
    ("(↑π / b) ^ (1 / 2) = c", [("b", "ℂ"), ("c", "ℂ")], {COMPLEX}),  # Lean does not print the type of 1 / 2
    ("↑N ^ (s - 1) = ↑N ^ (1 / 2)", [("N", "ℕ"), ("s", "ℂ")], {COMPLEX}),
    ("‖↑x ^ s‖ = x ^ t", [("x", "ℝ"), ("t", "ℝ"), ("s", "ℂ")], {REAL, COMPLEX}),
    ("z ^ n = 1", [("z", "ℂ"), ("n", "ℕ")], set()),
    ("q ^ (x✝ + 1) = 0", [("q", "ℂ"), ("x", "ℂ"), ("x✝", "ℕ")], set()),  # `x✝` is not `x`
    ("‖z‖ ^ s.re = 1", [("z", "ℂ"), ("s", "ℂ")], set()),
])
def test_which_powers_a_proof_has(target, hyps, told):
    said = notes(target, *hyps)
    assert {words for words in (REAL, INFINITE, COMPLEX) if words in said} == told


def test_one_name_for_two_things_calls_for_no_note_on_powers():
    goals = [{"target": "q ^ x✝ = 1", "hyps": [{"name": "x✝", "type": kind}]} for kind in ("ℕ", "ℂ")]
    node = SimpleNamespace(goals_before=goals, goals_after=[])
    assert COMPLEX not in " ".join(conventions.notes(SimpleNamespace(root=SimpleNamespace(walk=lambda: [node]), statement="")))


@pytest.mark.parametrize("target, hyps, told", [
    ("p / q + p % q = r", [("p", "K[X]"), ("q", "K[X]")], True),
    ("π * (q / π) = r", [("q", "(↥K)[X]")], True),
    ("a = b / q", [("q", "Polynomial ℚ")], True),
    ("n ≤ p.natDegree / 2", [("p", "R[X]")], False),  # a quotient of numbers
    ("|x - ↑a / ↑b| < 1 / ↑b ^ p.natDegree", [("x", "ℝ"), ("p", "ℤ[X]")], False),
    ("eval x p / eval x q = 1", [("p", "ℝ[X]"), ("q", "ℝ[X]")], False),
    ("p /ₘ q = 0", [("p", "R[X]"), ("q", "R[X]")], False),  # has a note of its own
])
def test_a_quotient_of_polynomials_and_other_quotients_beside_polynomials(target, hyps, told):
    assert ("The quotient of two polynomials" in notes(target, *hyps)) == told


@pytest.mark.parametrize("target, hyps, told", [
    ("z * b i * c = z * (b i * c)", [("inst", "NonUnitalNonAssocSemiring A")], "`A`"),
    ("a * (b * c) * d = e", [("inst", "Mul M")], "`M`"),
    ("a * b * c = d", [("inst", "Semiring R")], None),
    ("a * b = c", [("inst", "Mul M")], None),
    ("ma * mb ∈ a * b", [("inst", "Mul M")], None),  # two products of two
    ("a * b * c = d", [("inst", "Mul G"), ("assoc", "∀ (a b c : G), a * b * c = a * (b * c)")], None),  # here it is assumed
])
def test_a_multiplication_that_need_not_be_associative(target, hyps, told):
    said = notes(target, *hyps)
    assert ("need not be associative" in said) == bool(told) and (told or "") in said


_SET, _E, _R = "Set Ω", "E", "ℝ"


@pytest.mark.parametrize("text, kinds, sign, on", [
    # what Lean's types say each sign works on
    ("∑ i ∈ s, f i / n = 1", {"f": "ι → ℚ", "n": "ℚ", "s": "Finset ι"}, "/", {"ℚ"}),
    ("∏ x ∈ s, (f x)⁻¹ = c", {"f": "α → ℝ≥0∞", "c": "ℝ≥0∞"}, "⁻¹", {"ℝ≥0∞"}),
    ("∀ (x : ℝ≥0), x - 1 ≤ x", {}, "-", {"ℝ≥0"}),
    ("∃ (i : Fin 3), i + 1 = 0", {}, "+", {"Fin"}),
    ("μ s / μ t ≤ 1", {"μ": "Measure Ω", "s": _SET, "t": _SET}, "/", {"ℝ≥0∞"}),
    ("(M * N)⁻¹ = N⁻¹ * M⁻¹", {"M": "Matrix n n ℝ", "N": "Matrix n n ℝ"}, "⁻¹", {"Matrix n n ℝ"}),
    ("‖x - y‖ / 2 < ε", {"x": _E, "y": _E, "ε": _R}, "/", {"ℝ"}),
    ("‖x - y‖ / 2 < ε", {"x": _E, "y": _E, "ε": _R}, "-", {"E"}),  # inside the norm it is the vectors
    ("‖x‖ₑ - 1 = 0", {"x": _E}, "-", {"ℝ≥0∞"}),
    ("‖x‖₊ - 1 = 0", {"x": _E}, "-", {"ℝ≥0"}),
    ("⌊x⌋₊ - 1 = k", {"x": _R, "k": "ℕ"}, "-", {"ℕ"}),
    ("⌊x / 2⌋ - 1 = k", {"x": _R, "k": "ℤ"}, "-", {"ℤ"}),
    ("⌊x / 2⌋ - 1 = k", {"x": _R, "k": "ℤ"}, "/", {"ℝ"}),
    ("√(x / y) = z", {"x": _R, "y": _R, "z": _R}, "/", {"ℝ"}),
    ("s.card - 1 = k", {"s": "Finset α", "k": "ℕ"}, "-", {"ℕ"}),
    ("(p / q).natDegree = 0", {"p": "ℝ[X]", "q": "ℝ[X]"}, "/", {"ℝ[X]"}),
    ("{x | x - a ∈ s} = t", {"a": "G", "s": "Set G", "t": "Set G"}, "-", {"G"}),
    ("(fun (x : ℝ) => x / 2) = g", {"g": "ℝ → ℝ"}, "/", {"ℝ"}),
    ("x ^ (n - 1) = y", {"x": _R, "n": "ℕ", "y": _R}, "-", {"ℕ"}),  # the exponent has a kind of its own
    ("(c / d) • v = w", {"c": "𝕜", "d": "𝕜", "v": _E, "w": _E}, "/", {"𝕜"}),
    ("∀ᵐ x ∂μ, f x / g x = 1", {"f": "α → ℝ", "g": "α → ℝ", "μ": "Measure α"}, "/", {"ℝ"}),
    ("(π / 2) * x = y", {"x": _R, "y": _R}, "/", {"ℝ"}),
    ("(g ∘ h) (a - b) = c", {"g": "ℝ → ℝ", "h": "ℤ → ℝ", "a": "ℤ", "b": "ℤ", "c": _R}, "-", {"ℤ"}),
    ("ENNReal.ofReal a - b = c", {"a": _R}, "-", {"ℝ≥0∞"}),
    ("p (x⁻¹)", {"p": "G → Prop", "x": "G"}, "⁻¹", {"G"}),
    # what they do not say: then the note is shown, to be safe
    ("∃ x, x - 1 = 0", {}, "-", {"?"}),
    ("↑p - ↑q = ↑r", {"p": "ℕ", "q": "ℕ", "r": "ℕ"}, "-", {"?"}),
    ("this is - no formula )", {}, "-", {"?"}),
])
def test_what_kind_of_number_a_sign_works_on(text, kinds, sign, on):
    from prooflens.conventions import _worked_on

    assert _worked_on([text], kinds)[sign] == on


def test_a_comment_calls_for_no_note():
    assert notes("a = b", statement="/-- the ℝ-valued √x -/ theorem t : a = b -- deriv f") == ""


def test_the_page_and_every_export_show_the_notes(tmp_path):
    source = "theorem t (x : ℝ) (h : x < 0) : √x = 0 := by\n  simp [h]"
    before = goal("g", "√x = 0", ("x", "ℝ", False), ("h", "x < 0", True))
    doc = _document(source, "by\n  simp [h]", [(None, "Lean.Parser.Tactic.simp", "simp [h]", [before], [])])
    note = "The square root of a negative real number is $0$."
    assert doc.theorems[0].to_json()["conventions"] == [note]
    page = tmp_path / "p.html"
    render.render(doc, None, page)
    assert note in page.read_text(encoding="utf-8") and conventions.HEAD in page.read_text(encoding="utf-8")
    assert ".conv li" in page.read_text(encoding="utf-8").split("function typeset")[1][:300]  # its formulas are typeset
    data = export.collect(doc, None, "exact")
    for text in (export.to_markdown(data), export.to_html(data), export.to_latex(data)):
        assert conventions.HEAD in text and "The square root of a negative real number is $0$." in text


@pytest.mark.skipif(not PACKAGES.is_dir() or not shutil.which("lean"), reason="needs Lean and a built Mathlib")
def test_lean_proves_every_convention():
    paths = os.pathsep.join(str(p / ".lake" / "build" / "lib" / "lean") for p in PACKAGES.iterdir() if p.is_dir())
    toolchain = (ROOT / "mathlib-workspace" / "lean-toolchain").read_text().strip()
    ran = subprocess.run(["lean", "+" + toolchain, str(ROOT / "tests" / "Conventions.lean")], capture_output=True, text=True,
                         encoding="utf-8", env={**os.environ, "LEAN_PATH": paths}, timeout=600)
    assert ran.returncode == 0 and not ran.stdout.strip(), ran.stdout[:2000]
