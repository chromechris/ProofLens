"""Checks the headings that name the proof principle of each set of steps, without Lean or a model.

What each heading is to say, and above which step, stands in tests/fixtures/Principles.lean itself, as a
comment there. Its trace is kept compressed. To record it again after a change of the extractor or the file:
  python -m prooflens extract tests\\fixtures\\Principles.lean
and compress build\\Principles.trace.json, with "file" set to the bare name."""
import gzip
import json
import re
from pathlib import Path

import pytest

from handmade import _document, goal
from prooflens import explain, export, principles
from prooflens.model import build_document

FIXTURES = Path(__file__).resolve().parent / "fixtures"
SOURCE = (FIXTURES / "Principles.lean").read_text(encoding="utf-8")
SECTIONS = re.findall(r"^/-! ### (.+) -/$", SOURCE, re.M)


@pytest.fixture(scope="module")
def doc():
    trace = json.loads(gzip.decompress((FIXTURES / "Principles.trace.json.gz").read_bytes()).decode("utf-8"))
    return build_document(trace, SOURCE)


def proof(doc, name):
    return next(t for t in doc.theorems if t.name == "Principles." + name)


def parts(thm):
    """Each part of a proof, with the lines of its Exact reading and the headings above them."""
    named, base = principles.headings(thm), thm.root.opening_goal()
    for part in thm.subproofs():
        lines = part.exact(None if part is thm.root else base)
        yield part, lines, named(part, lines)


def names(thm, reader="exact"):
    return [h["text"][reader]["name"] for _, _, headings in parts(thm) for h in headings]


def details(thm, reader="exact"):
    return [h["text"][reader]["detail"] for _, _, headings in parts(thm) for h in headings]


def written_out():
    """What the comments in the file ask for: by the section and the theorem, (line of the step, heading)."""
    wanted, section, name, above = {}, "", "", []
    for number, line in enumerate(SOURCE.splitlines(), 1):
        if found := re.match(r"/-! ### (.+) -/$", line):
            section = found[1]
        elif found := re.match(r"\s*-- (#+ .+)", line):
            above.append(found[1])
            continue
        elif found := re.match(r"(?:theorem|def) (\S+)", line):
            name = found[1]
            wanted.setdefault(section, {})[name] = []
        for heading in above:
            wanted[section][name].append((number, heading))
        above = []
    return wanted


@pytest.mark.parametrize("section", SECTIONS)
def test_each_set_of_steps_is_headed_by_its_principle(doc, section):
    told = {}
    for name in written_out()[section]:
        thm = next((t for t in doc.theorems if t.name == "Principles." + name), None)
        nodes = thm.nodes() if thm else {}
        told[name] = [] if not nodes else sorted(
            ((nodes[lines[h["line"]]["steps"][0]].start[0],
              "#" * (h["level"] + 1) + " " + h["text"]["exact"]["name"] + (f" [{d}]" if (d := h["text"]["exact"]["detail"]) else ""))
             for _, lines, headings in parts(thm) for h in headings), key=lambda told: told[0])
    assert told == written_out()[section]


def test_the_file_asks_for_a_heading_of_every_proof_in_it(doc):
    wanted = written_out()
    asked = {name for told in wanted.values() for name in told}
    there = {t.name.removeprefix("Principles.") for t in doc.theorems if t.root is not None}
    assert there <= asked and len(SECTIONS) == 14 and sum(len(told) for told in wanted.values()) > 150
    # Where Lean's record does not settle the principle, there is no heading at all, or only for a part.
    assert {name for name, told in wanted["Where nothing is said"].items() if not told}


def test_a_mathematician_reads_ordinary_notation_and_a_learner_of_lean_its_own(doc):
    for thm in doc.theorems:
        for _, _, headings in parts(thm) if thm.root else ():
            for h in headings:
                texts = h["text"]
                assert texts["undergraduate"] == texts["mathematician"] and texts["lean_learner"] == texts["exact"]
                assert "`" not in texts["mathematician"]["name"] + texts["mathematician"]["detail"]
                assert "$" not in texts["exact"]["name"] + texts["exact"]["detail"]
                assert h["about"].endswith(".") or h["about"].endswith(".)") or h["key"] in ("case", "base", "step", "part") or not h["about"]
    odd = proof(doc, "odd_square")
    assert (names(odd), details(odd)) == (["Proof by contrapositive"], ["prove `¬Even n → ¬Even (n ^ 2)` instead"])
    assert details(odd, "mathematician") == [
        "prove “if it is not true that $n$ is even, then it is not true that $n^{2}$ is even” instead"]
    ranges = proof(doc, "exhaustion_interval")
    assert details(ranges)[0] == "3 possible values of `n`, each checked"
    assert details(ranges, "undergraduate")[0] == "3 possible values of $n$, each checked"
    # Which tactic did it is told to those who read Lean.
    automatic = proof(doc, "automatic")
    assert details(automatic) == ["found by `omega`; Lean records no intermediate steps"]
    assert details(automatic, "mathematician") == ["found by an automatic tactic; no intermediate steps are recorded"]


def test_an_induction_built_into_a_theorem_is_told_as_one(doc):
    # Its hypotheses are about one kind of claim: they are no base case and step of the claim that the reader sees.
    (first, *parts_of_it) = [h for _, _, headings in parts(proof(doc, "induction_built_into_a_theorem")) for h in headings]
    assert first["about"].startswith("The theorem used here has an induction built into it") and first["text"]["mathematician"]["detail"] == ""
    assert [h["text"]["exact"]["name"].split(" · ")[0] for h in parts_of_it] == ["Part 1 of 2", "Part 2 of 2"]


def test_words_inside_quoted_words_have_quotation_marks_of_their_own():
    goals = [goal("g", "False", ("a", "ℕ", False), ("b", "ℕ", False))]
    say = principles._sayer(goals, "mathematician")
    assert say("¬IsUnit a ∧ ¬IsUnit b") == "“‘it is not true that $a$ is a unit’, and it is not true that $b$ is a unit”"
    assert say("IsUnit a") == "“$a$ is a unit”" and say("a = b") == "$a = b$"
    # What is not known in ordinary notation, or too long for a heading, is left out there.
    assert say("a✝ = b") is None and say("a = b ∧ " * 30 + "a = b") is None
    assert principles._sayer(goals, "exact")("a✝ = b") == "`a✝ = b`"


def test_a_heading_says_where_an_equation_holds_and_how_its_arithmetic_goes():
    """`↑a = 0` in the field K, which Lean prints without a word on K: "Case 1 of 2: $a = 0$" would be another case."""
    known = goal("g", "False", ("a", "ℕ", False), ("b", "ℕ", False), ("K", "Type", False), ("h", "↑a = 0", True))
    known["hyps"][-1]["traps"] = ["hidden\t↑a = 0\tK"]
    traps = {"↑a = 0": {"hidden\t↑a = 0\tK"}, "¬↑a = 0": {"hidden\t↑a = 0\tK"}, "b < a - 1": {"natSub"}, "b = a - 1": {"natSub"}}
    say = principles._sayer([known], "mathematician", traps)
    assert say("↑a = 0") == "$a = 0$ in $K$" and say("¬↑a = 0") == r"$a \ne 0$ in $K$" and say("a = b") == "$a = b$"
    assert say("↑a = 0 ∨ a = b") is None  # it holds of a part only, and nothing on record says of the rest what it is about
    assert say("b < a - 1") == "$b < a - 1$ (subtraction of natural numbers stops at 0)"
    assert principles._sayer([known], "lean_learner", traps)("↑a = 0") == "`↑a = 0`"  # this reader has Lean's own text
    assert principles._noted_once(f"Case 1 of 2: {say('b < a - 1')}", f"{say('b < a - 1')}, or {say('b = a - 1')}") == [
        "Case 1 of 2: $b < a - 1$ (subtraction of natural numbers stops at 0)", "$b < a - 1$, or $b = a - 1$"]


def test_the_headings_stand_beside_the_reading_and_change_nothing_in_it(doc):
    thm = proof(doc, "two_principles")
    root = thm.to_json()["root"]
    assert [h["text"]["exact"]["name"] for h in root["headings"]] == [
        "Proof by contradiction", "Proof by cases", "Case 1 of 2: `Even n` · Derivation of a contradiction",
        "Case 2 of 2: `Odd n` · Derivation of a contradiction"]
    assert root["exact"] == thm.root.exact() and not any("Proof by" in line["text"] for line in root["exact"])
    # A model is told nothing of them, so what it has written stays valid.
    prompt = "\n".join(explain.sheet(t, part, doc.consts).text for t in (thm, proof(doc, "infinite_primes")) for part in t.subproofs())
    assert "Proof by" not in prompt and "contradiction, " not in prompt


def test_a_heading_stands_above_the_first_sentence_about_its_steps():
    headings = [{"line": 0, "n": 1}, {"line": 2, "n": 2}, {"line": 3, "n": 3}, {"line": 9, "n": 4}]
    items = [{"lines": [0]}, {"lines": [1, 2]}, {"lines": []}, {"lines": [5]}]
    assert {i: [h["n"] for h in placed] for i, placed in principles.place(headings, items).items()} == {0: [1], 1: [2], 3: [3]}


def test_nothing_is_said_of_a_proof_that_lean_did_not_accept_or_that_was_read_before(doc, monkeypatch):
    unfinished = proof(doc, "unfinished")
    assert unfinished.status == "incomplete" and principles.reading(unfinished) is None
    assert not any(headings for _, _, headings in parts(unfinished))
    # A trace of an older version of ProofLens holds nothing to tell the principles by.
    of_today = {"Patterns", "Names"}
    for trace in (t for t in sorted(FIXTURES.glob("*.trace.json")) if t.name.partition(".")[0] not in of_today):
        source = next(p for p in (FIXTURES / trace.name.replace(".trace.json", ".lean"),
                                  FIXTURES.parent.parent / "examples" / trace.name.replace(".trace.json", ".lean")) if p.exists())
        old = build_document(json.loads(trace.read_text(encoding="utf-8")), source.read_text(encoding="utf-8"))
        assert not any(headings for t in old.theorems if t.root for _, _, headings in parts(t))
        assert all(t.to_json()["root"]["headings"] == [] for t in old.theorems if t.root)


def test_a_proof_is_never_lost_over_its_headings(doc, monkeypatch):
    thm = proof(doc, "two_principles")
    lines = thm.root.exact()

    def fails(*_):
        raise KeyError("something not thought of")

    with monkeypatch.context() as m:
        m.setattr(principles.Reading, "_take", fails)
        assert principles.headings(thm)(thm.root, lines) == []
        assert thm.to_json()["root"]["exact"] == lines
    with monkeypatch.context() as m:
        m.setattr(principles.Reading, "headings", fails)
        assert principles.headings(thm)(thm.root, lines) == []
    assert len(principles.headings(thm)(thm.root, lines)) == 4


def test_no_proof_here_goes_without_headings_because_of_an_error(doc):
    """`principles.headings` says nothing where it fails, so what it would not say is asked for here."""
    for thm in doc.theorems:
        found = principles.reading(thm)
        for part in thm.subproofs() if found else ():
            found.headings(part, part.exact(None if part is thm.root else thm.root.opening_goal()))


def test_a_statement_is_the_claim_for_some_value():
    of = principles._is_instance
    assert of("0 < 5", "n < 5", "n") and of("P (k + 1)", "P n", "n") and of("(k + 1) * (k + 1 + 1) = 2", "n * (n + 1) = 2", "n")
    assert of("(k + 1)! ∣ k + 1", "n ! ∣ n", "n") and of("(k + 1).choose 2 = 1", "n.choose 2 = 1", "n") and of("x✝² = a", "x✝ = a", None)
    # Another claim, or not the same value in every place.
    assert not of("0 < 6", "n < 5", "n") and not of("Q 0", "P n", "n") and not of("(k + 1) * (k + 2) = 2", "n * (n + 1) = 2", "n")
    assert principles._opened("∀ (x y : A), P x → P y → P (x + y)") == (["P x", "P y"], "P (x + y)")
    assert principles._opened("∀ᶠ x in l, p x") == ([], "∀ᶠ x in l, p x") and principles._conclusion("∀ m < n, P m") == "P m"


def test_the_two_sides_of_a_claim():
    sides = principles._two_sides
    assert sides("p ↔ q") == ("p", "q") and sides("p → q → r", "→") == ("p", "q → r")
    assert sides("(p → q) → r", "→") == ("p → q", "r") and sides("(p) ∧ (q) ↔ r") == ("(p) ∧ (q)", "r")
    # Another sign holds the claim together, or what follows is said of a variable.
    assert sides("p → q ↔ r", "→") is None and sides("p ↔ q → r") == ("p", "q → r")
    assert sides("∀ n, p n → q", "→") is None and sides("(∀ n, p n) → q", "→") == ("∀ n, p n", "q")
    assert sides("∃ n, a = n", "=") is None and sides("a = b ∧ c = d", "=") is None and sides("a = b", "=") == ("a", "b")
    assert sides("p ∧ q") is None
    opposite = principles._opposite
    assert opposite("p", "¬p") and opposite("¬(p ∧ q)", "p ∧ q") and opposite("a ≠ b", "a = b") and opposite("a ∈ s", "a ∉ s")
    assert not opposite("p", "p") and not opposite("p", "¬q") and not opposite("a < b", "b ≤ a")


def reading_of(thm, reader, items):
    """A model's reading of a proof: for its first part the sentences given, for the others the Exact lines."""
    saved = {}
    for part, lines, _ in parts(thm):
        saved[part.id] = {"title": "", reader: items if part is thm.root else [
            {"text": line["text"], "lean": line["lean"], "steps": line["steps"], "lines": [i], "exact": True} for i, line in enumerate(lines)]}
    return {"model": "a model", "theorems": {thm.id: {"subproofs": saved, "findings": []}}, "failed": {}}


def test_the_documents_have_the_headings_above_the_steps(doc):
    thm = proof(doc, "two_principles")
    exact = export.collect(doc, None, "exact", ids={thm.id})
    assert "The headings, such as \"Proof by cases\", name the principle by which each set of steps argues" in exact["made"]
    md = export.to_markdown(exact)
    assert ("\n\n**Proof by contradiction** — assume `h : n % 2 ≠ 0 ∧ n % 2 ≠ 1`, and derive a contradiction\n\n- `by_contra! h` Adds") in md
    assert "\n\n**Proof by cases** — `Even n`, or `Odd n`\n\n- `rcases Nat.even_or_odd n with he | ho` Splits" in md and "\n\n\n" not in md
    tex = export.to_latex(exact)
    assert "\\item[] \\textbf{Proof by contradiction} --- assume" in tex
    page = export.to_html(exact)
    assert '<li class="pp" style="margin-left:0.0rem"><b>Proof by contradiction</b> <span class="how">— assume <code>' in page
    assert '<li class="pp within" style="margin-left:0.0rem"><b>Proof by cases</b>' in page
    # The steps inside a step keep their place under it, and so do the headings above them.
    inner = export.to_markdown(export.collect(doc, None, "exact", ids={proof(doc, "if_tactic").id}))
    assert "\n\n  **Case 1 of 2: `p` · Direct proof**\n\n  - " in inner and "\n\n**Proof by cases** — `p`, or `¬p`\n\n- `if h : p` This block" in inner

    lines = thm.root.exact()
    items = [{"text": "Let $n$ be a number.", "steps": ["t"], "lines": [0], "fixed": True},
             {"text": "Suppose not.", "steps": lines[1]["steps"], "lines": [1]},
             {"text": "Then $n$ is even or odd, and either is impossible.", "steps": ["t"], "lines": list(range(2, len(lines)))}]
    data = export.collect(doc, reading_of(thm, "undergraduate", items), "undergraduate", ids={thm.id})
    assert "fixed rules read it from the proof Lean built, with no model" in data["made"]
    heads = [[h["name"] for h in item["heads"]] for item in data["proofs"][0]["parts"][0]["items"]]
    assert heads[0] == [] and heads[1] == ["Proof by contradiction"] and heads[2][0] == "Proof by cases"
    md = export.to_markdown(data)
    # An undergraduate is told what a principle is, where it first occurs.
    assert ("**Proof by contradiction** — assume $n \\bmod 2 \\ne 0 \\land n \\bmod 2 \\ne 1$, and derive a contradiction  \n"
            "*To prove a claim by contradiction, assume that it is false, and derive something impossible.*\n\nSuppose not.\n") in md
    assert md.count("*The proof distinguishes cases") == 1
    assert "\\noindent \\textbf{Proof by contradiction} --- assume $n \\bmod 2" in export.to_latex(data)
    assert '<p class="pp"><b>Proof by contradiction</b>' in export.to_html(data)
    told = export.collect(doc, reading_of(thm, "mathematician", items), "mathematician", ids={thm.id})
    assert "To prove a claim by contradiction" not in export.to_markdown(told)


def test_a_document_without_headings_does_not_speak_of_them():
    trace = json.loads((FIXTURES / "Kinds.trace.json").read_text(encoding="utf-8"))
    old = build_document(trace, (FIXTURES / "Kinds.lean").read_text(encoding="utf-8"))
    assert "The headings" not in export.collect(old, None, "exact")["made"]
