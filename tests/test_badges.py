"""The badge "Checked by Lean" against Lean's own `#print axioms`.

tests/fixtures/badges holds small files with the right answer under each statement
(`-- want:`; most were written before the first run, a few were wrong or left open and were
settled by what Lean said), the extractor's traces of them, and in lean_answers.json what
Lean 4.36.0 printed for each statement. (An `example` has no name to ask about: Lean was asked about the
same text with `theorem twin_N` for `example`.) If the extractor changes, make the traces anew.
"""
import json
import re
from pathlib import Path

import pytest

from prooflens.export import collect, to_html, to_latex, to_markdown
from prooflens.model import build_document

FOLDER = Path(__file__).resolve().parent / "fixtures/badges"
FILES = sorted(p.stem for p in FOLDER.glob("*.lean"))
ANSWERS = json.loads((FOLDER / "lean_answers.json").read_text(encoding="utf-8"))
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def load(stem):
    trace = json.loads((FOLDER / f"{stem}.trace.json").read_text(encoding="utf-8"))
    source = (FOLDER / f"{stem}.lean").read_text(encoding="utf-8")
    return build_document(trace, source), source


def badge(thm) -> str:
    """What the page says of a statement, in the words of the `want` lines."""
    if thm.status in ("error", "incomplete"):
        return {"error": "error", "incomplete": "sorry"}[thm.status]
    said = []
    for rest in thm.rests:
        names = re.findall(r"`([^`]+)`", rest["text"])
        said.append({"unproved": "on ", "axiom": "axiom ", "compiler": "compiler"}[rest["kind"]]
                    + (" ".join(names).replace("«", "").replace("»", "") if rest["kind"] != "compiler" else ""))
    return " ; ".join(said) or "ok"


def wanted(source: str) -> list[tuple[int, str]]:
    return [(n, line[8:].strip()) for n, line in enumerate(source.splitlines(), 1) if line.startswith("-- want:")]


@pytest.mark.parametrize("stem", FILES)
def test_every_badge_is_the_one_written_under_the_statement(stem):
    doc, source = load(stem)
    wants = wanted(source)
    assert wants
    before = 0
    for line, want in wants:
        thm = [t for t in doc.theorems if before < t.start[0] < line][-1]
        assert badge(thm) == want, f"{stem}: {thm.label}"
        before = line


@pytest.mark.parametrize("stem", FILES)
def test_no_badge_disagrees_with_lean(stem):
    doc, _ = load(stem)
    asked = set()
    for thm in doc.theorems:
        names = [thm.name, *thm.others] if thm.name != "example" else [
            n for n in (f"example, line {k}" for k in range(thm.start[0], thm.end[0] + 1)) if n in ANSWERS[stem]]
        if not set(names) & set(ANSWERS[stem]):
            continue  # a definition or an instance
        asked |= set(names)
        axioms = {a for n in names for a in ANSWERS[stem][n]}
        kinds = {r["kind"] for r in thm.rests}
        stands = thm.status in ("verified", "term") and "unproved" not in kinds
        assert stands == ("sorryAx" not in axioms), thm.label
        if thm.status in ("verified", "term"):
            own = axioms - STANDARD - {"sorryAx"}
            assert ("compiler" in kinds) == any("._native." in a for a in own), thm.label
            assert ("axiom" in kinds) == any("._native." not in a for a in own), thm.label
    assert asked == set(ANSWERS[stem])  # nothing was left out


@pytest.mark.parametrize("stem", FILES)
def test_the_documents_say_the_same_as_the_page(stem):
    doc, _ = load(stem)
    if not any(t.status == "verified" for t in doc.theorems):
        return
    unproved = [t for t in doc.theorems if t.status == "verified" and any(r["kind"] == "unproved" for r in t.rests)]
    data = collect(doc, None, "exact")
    for text in (to_markdown(data), to_latex(data), to_html(data)):
        assert text.count("Not proved yet: Lean accepts") == len(unproved)
        assert ("Also in this file, and not proved" in text) == any(
            t.status in ("error", "incomplete") for t in doc.theorems)


def test_a_silenced_report_is_said_to_be_missing():
    doc, _ = load("quiet_gaps")
    said = {t.name: t.problems for t in doc.theorems}
    assert "The file keeps Lean's warning about it from being shown" in said["hushed"][0]
    assert "The file keeps the report from being shown" in said["swallowed_error"][0]
    assert said["admitted"] == ["declaration uses `sorry`"]
