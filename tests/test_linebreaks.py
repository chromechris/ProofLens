"""Long formulas go on in the next line instead of running off the page."""
import json
import re

import pytest

from handmade import limit_doc
from prooflens import export, render
from prooflens.linebreaks import breakable, changed, in_text

LONG = (r"\operatorname{iteratedDeriv}(n, \operatorname{fourierTransform}(\operatorname{indicator}(s, f)), "
        r"\operatorname{toReal}(\operatorname{volume}(U)))")
MARK = r"\allowbreak "


@pytest.mark.parametrize("math, broken", [
    # Functions of functions, with no relation or operator that a line could end after.
    (LONG, r"\operatorname{iteratedDeriv}(n, ¦\operatorname{fourierTransform}(\operatorname{indicator}(s, ¦f)), "
           r"\operatorname{toReal}(\operatorname{volume}(U)))"),
    # Before words set in the formula.
    (r"\operatorname{IsOpen}(\operatorname{inverseImage}(p, U))\text{ and }\operatorname{IsClosed}(Z)",
     r"\operatorname{IsOpen}(\operatorname{inverseImage}(p, U))¦\text{ and }\operatorname{IsClosed}(Z)"),
    # Where there is no comma: after the bracket that opens the arguments of a function.
    (r"\operatorname{kernelSubobject}(\operatorname{factorThruImage}(\operatorname{composition}(f)))",
     r"\operatorname{kernelSubobject}(¦\operatorname{factorThruImage}(¦\operatorname{composition}(f)))"),
])
def test_a_chain_of_functions_gets_places_to_break(math, broken):
    assert breakable(math, "¦") == broken
    assert breakable(math) == broken.replace("¦", MARK)


@pytest.mark.parametrize("math", [
    "x", r"\operatorname{IsOpen}(U)", "",
    "a + b = c + d + e + f + g + h + i + j + k + l + m + n + o + p",  # a line may end after any of these signs as it is
    r"x_{\operatorname{firstIndex}, \operatorname{secondIndex}, \operatorname{thirdIndex}, \operatorname{fourthIndex}}",  # not in an index
    r"\left(\operatorname{firstFunction}, \operatorname{secondFunction}, \operatorname{thirdFunction}\right)",  # nor between these brackets
    r"\frac{\operatorname{firstFunction}(\operatorname{ofIt})}{\operatorname{secondFunction}(\operatorname{ofIt})}",
    r"\operatorname{unfinished(\operatorname{firstFunction}, \operatorname{secondFunction}, x" + "\\",  # what is not understood stays
])
def test_other_formulas_stay_as_they_are(math):
    assert breakable(math) == math


def test_nothing_but_the_marks_is_added():
    for math in (LONG, LONG + ", " + LONG, LONG.replace("n", r"\varphi_{n}")):
        assert breakable(math) != math and breakable(math).replace(MARK, "") == math


def test_the_formulas_of_a_text_and_not_the_lean_code_in_it():
    text = f"By `f $x$ ({LONG})` we get ${LONG}$, so $x = 1$."
    assert in_text(text) == f"By `f $x$ ({LONG})` we get ${breakable(LONG)}$, so $x = 1$."
    assert changed([{"a": text, "b": ["$x$", None, 3]}]) == {LONG: breakable(LONG)}
    assert in_text("nothing here") == "nothing here" and changed({}) == {}


def test_only_the_drawing_of_a_page_takes_the_marks(tmp_path):
    # What is copied from the page is the formula as it is.
    doc = limit_doc()
    said = {"theorems": {doc.theorems[0].id: {"parts": {}, "overview": [f"We show ${LONG}$."]}}}
    data = json.loads(render.render(doc, said, tmp_path / "page.html"))
    assert data["breaks"] == {LONG: breakable(LONG)}
    assert MARK not in json.dumps(data["explanations"]) and MARK.strip() not in json.dumps(data["theorems"])
    page = (tmp_path / "page.html").read_text(encoding="utf-8")
    assert "DATA.breaks" in page and re.search(r"function fitFormulas\(", page)


def test_on_paper_a_line_ends_there_only_where_it_must():
    # TeX weighs the places: those after a relation or an operator come first.
    assert export._tex_math(LONG).count(r"\penalty900") == 2 and r"\allowbreak" not in export._tex_math(LONG)
    assert r"\penalty900" not in export._tex_math("x + y = z")
