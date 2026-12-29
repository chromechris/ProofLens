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
    return " ".join(conventions.notes(SimpleNamespace(root=SimpleNamespace(walk=lambda: [node]), statement=statement)))


@pytest.mark.parametrize("target, hyps, words", [
    ("deriv f x = 0", [("f", "ℝ → ℝ")], "not differentiable"),
    ("∑' n, f n = 0", [], "does not converge"),
    ("∫ x, f x ∂μ = 0", [], "not integrable"),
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
    ("s ≤ t", [("s", "Set X"), ("t", "Set X"), ("inst", "TopologicalSpace X")]),
    ("↑i + 1 = m", [("i", "Fin k")]),  # a sum of natural numbers
])
def test_no_convention_is_told_where_none_is_met(target, hyps):
    assert notes(target, *hyps) == ""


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
