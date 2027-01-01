"""Checks the documents a reading is exported as, and the pieces of first-run setup, without
Lean, a model or a network."""
import json
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

from prooflens import export, firstrun
from prooflens.explain import LATEX_COMMANDS
from prooflens.model import build_document

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "packaging"))


def load(stem="MathlibBasics"):
    trace = json.loads((ROOT / f"tests/fixtures/{stem}.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (ROOT / f"examples/{stem}.lean").read_text(encoding="utf-8"))


def readings(doc, name="sq_nonneg_cases"):
    """One proof with a reading for the mathematician: a sentence, and a line standing in for one."""
    thm = next(t for t in doc.theorems if t.name == name)
    parts = {}
    for sub in thm.subproofs():
        lines = sub.exact(None if sub is thm.root else thm.root.opening_goal())
        items = [{"text": "Let $x \\in \\mathbb{R}$; we show $0 \\le x^2$, using `le_or_gt`.", "steps": [sub.id], "lines": [0]}]
        items += [{"text": line["text"], "lean": line["lean"], "steps": line["steps"], "lines": [i], "exact": True}
                  for i, line in enumerate(lines[1:], 1)]
        parts[sub.id] = {"title": "Squares are $\\ge 0$", "mathematician": items}
    entry = {"subproofs": parts, "findings": [],
             "overview": {"mathematician": [{"text": "Two cases, by the sign of $x$.", "steps": [], "lines": [1]}],
                          "dropped": {"mathematician": 1}}}
    return thm, {"model": "a model", "theorems": {thm.id: entry}, "failed": {}}


def test_a_reading_is_collected_with_its_marks_and_what_it_lacks_is_said():
    doc = load()
    thm, saved = readings(doc)
    data = export.collect(doc, saved, "mathematician")
    assert [p["name"] for p in data["proofs"]] == ["sq_nonneg_cases"]
    assert data["left_out"] == len([t for t in doc.theorems if t.root and t.status == "verified"]) - 1
    proof = data["proofs"][0]
    assert proof["overview"] == ["Two cases, by the sign of $x$."] and proof["source"].startswith("/--")
    assert [p["depth"] for p in proof["parts"]] == [0, 1] and proof["parts"][1]["head"] == "·"
    assert proof["parts"][0]["items"][1]["exact"] and "a model" in data["made"]
    # The Exact reading needs no model and covers every proof Lean accepted.
    exact = export.collect(doc, None, "exact")
    assert len(exact["proofs"]) == data["left_out"] + 1 and "No AI model" in exact["made"]
    with pytest.raises(export.ExportError, match="no proof here has the Undergraduate reading"):
        export.collect(doc, saved, "undergraduate")


def test_a_document_names_who_wrote_a_summary_and_how_far_to_trust_it():
    doc = load()
    thm, saved = readings(doc)
    made = export.collect(doc, saved, "mathematician")["made"]
    assert "one summary sentence in 10" in made and "392" not in made
    saved["theorems"][thm.id]["overview"]["by"] = {"mathematician": {"name": "claude-opus-5-5 (Claude API)"}}
    data = export.collect(doc, saved, "mathematician")
    assert "summary sentence in 10" not in data["made"] and "by claude-opus-5-5 (Claude API) instead: in an audit none" in data["made"]
    assert "**In short (by claude-opus-5-5 (Claude API)).** Two cases" in export.to_markdown(data)
    assert "(by claude-opus-5-5 (Claude API))" in export.to_latex(data)


def test_markdown_latex_and_web_page_keep_formulas_code_and_lean_s_record_apart(tmp_path):
    doc = load()
    _, saved = readings(doc)
    data = export.collect(doc, saved, "mathematician")

    md = export.to_markdown(data)
    assert "## sq_nonneg_cases" in md
    assert ("**In short.** Two cases, by the sign of $x$. "
            "*(One sentence of this summary did not pass its check and is left out.)*") in md
    assert "> **Lean's record:** `rcases le_or_gt 0 x with h | h` Splits this into 2 goals" in md
    assert "```lean\ntheorem sq_nonneg_cases (x : ℝ) : 0 ≤ x ^ 2\n```" in md

    tex = export.to_latex(data)
    assert tex.startswith("\\documentclass") and tex.rstrip().endswith("\\end{document}")
    assert "Let $x \\in \\mathbb{R}$; we show $0 \\le x^2$, using \\texttt{le\\_or\\_gt}." in tex
    assert "\\subsection*{Squares are $\\ge 0$}" in tex
    # Lean's symbols are typeset, not left as characters a LaTeX font may lack.
    assert "\\ensuremath{\\mathbb{R}}" in tex and "ℝ" not in tex and "≤" not in tex
    assert "\\begin{leanrecord}\\texttt{rcases\\ le\\_or\\_gt\\ 0\\ x\\ with\\ h\\ \\textbar{}\\ h}" in tex
    assert all(ord(ch) < 128 or ch.isalpha() for ch in tex), sorted({ch for ch in tex if ord(ch) > 127})

    page = export.to_html(data)
    assert "<b>In short.</b> Two cases, by the sign of $x$." in page
    assert '<div class="record nomath"><b>Lean\'s record</b><code>rcases le_or_gt 0 x with h | h</code>' in page
    assert "using <code>le_or_gt</code>" in page and "katex.min.js" in page
    assert "theorem sq_nonneg_cases (x : ℝ) : 0 ≤ x ^ 2" in page  # escaped where needed, never dropped

    for kind in ("md", "tex", "html"):
        written = export.export(doc, saved, "mathematician", kind, tmp_path / "out" / "A reading")
        assert written.suffix == "." + kind and written.stat().st_size > 500
    listed = export.to_markdown(export.collect(doc, None, "exact"))
    assert "- `rcases le_or_gt 0 x with h | h` Splits this into 2 goals" in listed


def test_a_step_that_fixed_rules_put_into_words_is_set_in_and_has_no_lean_in_it():
    doc = load()
    thm, saved = readings(doc)
    part = saved["theorems"][thm.id]["subproofs"][thm.root.id]["mathematician"]
    part[1]["said"] = "This leaves 2 parts, each to be proved separately. (1) Known: $0 \\le x$."
    data = export.collect(doc, saved, "mathematician")
    first, second = data["proofs"][0]["parts"][0]["items"][:2]
    assert (second["text"], second["lean"], second["exact"], second["said"]) == (part[1]["said"], "", False, True)
    assert not first["said"]
    # A paragraph of its own: the sentence before it was written by a model, this one was not.
    assert [len(p) for p in export._paragraphs(data["proofs"][0]["parts"][0]["items"][:2])] == [1, 1]
    assert "the step is put into words by fixed rules as well, from Lean's record, and set in from the margin" in data["made"]
    assert "\n> This leaves 2 parts, each to be proved separately. (1) Known: $0 \\le x$.\n" in export.to_markdown(data)
    assert "\\begin{byrules}This leaves 2 parts, each to be proved separately. (1) Known: $0 \\le x$.\\end{byrules}" in export.to_latex(data)
    assert "\\newenvironment{byrules}" in export.to_latex(data)
    assert '<p class="byrules">This leaves 2 parts, each to be proved separately.' in export.to_html(data)
    # A learner of Lean is shown Lean's line, and told so.
    saved["theorems"][thm.id]["subproofs"] = {i: {**sub, "lean_learner": [dict(item) for item in sub["mathematician"]]}
                                              for i, sub in saved["theorems"][thm.id]["subproofs"].items()}
    assert "the line of the Exact reading is shown and marked as Lean's record" in export.collect(doc, saved, "lean_learner")["made"]


@pytest.mark.skipif(export.find_browser() is None, reason="no Edge or Chrome to print with")
def test_a_pdf_is_printed_by_the_browser_without_a_window(tmp_path, monkeypatch):
    doc = load()
    _, saved = readings(doc)
    monkeypatch.chdir(tmp_path)  # a path given relative to here must still be found by the browser
    written = export.export(doc, saved, "mathematician", "pdf", Path("out") / "A reading",
                            katex_dir=ROOT / "prooflens" / "vendor" / "katex")
    assert written.read_bytes().startswith(b"%PDF") and written.stat().st_size > 5000


def test_a_model_download_reports_how_far_it_is_and_says_what_went_wrong(monkeypatch):
    replies = {"good": [{"status": "pulling manifest"}, {"status": "pulling", "total": 4_000_000_000, "completed": 1_000_000_000},
                        {"status": "success"}],
               "bad": [{"error": "pull model manifest: file does not exist"}]}

    class Ollama(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            self.send_response(200)
            self.end_headers()
            for event in replies[body["model"]]:
                self.wfile.write((json.dumps(event) + "\n").encode())

        def do_GET(self):
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b'{"models": []}')

    server = ThreadingHTTPServer(("127.0.0.1", 0), Ollama)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    monkeypatch.setattr(firstrun, "_ollama_host", lambda: f"http://127.0.0.1:{server.server_address[1]}")
    try:
        said = []
        firstrun.download_model("good", said.append)
        assert said == ["Downloading good: pulling manifest", "Downloading good: 1.0 GB of 4.0 GB (25%)",
                        "Downloading good: success", "good is downloaded."]
        with pytest.raises(firstrun.SetupError, match="file does not exist"):
            firstrun.download_model("bad")
        with pytest.raises(firstrun.SetupError, match="stopped"):
            firstrun.download_model("good", should_stop=lambda: True)
        assert firstrun.ollama_running()
    finally:
        server.shutdown()
    monkeypatch.setattr(firstrun, "_ollama_host", lambda: "http://127.0.0.1:9")
    assert not firstrun.ollama_running(timeout=0.5)


def test_a_pdf_that_arrives_after_the_browser_has_returned_is_waited_for(tmp_path, monkeypatch):
    """Edge 159 answers at once and lets another process write the file."""
    import sys

    late = tmp_path / "late.py"
    late.write_text(
        "import sys, time\n"
        "out = next(a for a in sys.argv if a.startswith('--print-to-pdf=')).split('=', 1)[1]\n"
        "time.sleep(1)\n"
        "f = open(out, 'wb'); f.write(b'%PDF-1.7 half'); f.flush()\n"
        "time.sleep(1)\n"
        "f.write(b' rest %%EOF'); f.close()\n", encoding="utf-8")
    real_start = export.stopping.start

    def returns_at_once(command, **options):
        export.subprocess.Popen([sys.executable, str(late), *command[1:]])
        return real_start([sys.executable, "-c", ""], **options)

    monkeypatch.setattr(export, "find_browser", lambda: "browser")
    monkeypatch.setattr(export.stopping, "start", returns_at_once)
    page = tmp_path / "p.html"
    page.write_text("x", encoding="utf-8")
    export.html_to_pdf(page, tmp_path / "out.pdf")
    assert (tmp_path / "out.pdf").read_bytes().endswith(b"%%EOF")

    monkeypatch.setattr(export, "PDF_WAIT", 0.3)
    monkeypatch.setattr(export.stopping, "start", lambda command, **o: real_start([sys.executable, "-c", ""], **o))
    with pytest.raises(export.ExportError, match="printed no PDF"):
        export.html_to_pdf(page, tmp_path / "never.pdf")


def test_a_document_says_what_is_not_proved():
    doc = build_document(json.loads((ROOT / "tests/fixtures/Rests.trace.json").read_text(encoding="utf-8")),
                         (ROOT / "tests/fixtures/Rests.lean").read_text(encoding="utf-8"))
    data = export.collect(doc, None, "exact")
    for text in (export.to_markdown(data), export.to_latex(data), export.to_html(data)):
        assert "Not proved yet: Lean accepts the steps of this proof" in text
        assert "assumed without proof" in text and "compiler being correct" in text
        assert "Also in this file, and not proved" in text and "it uses sorry" in text


def test_a_file_without_steps_says_there_is_nothing_to_export():
    source = "theorem t : 1 = 1 := rfl\n"
    trace = {"file": "T.lean", "lean": "4", "messages": [], "decls": [], "consts": {}, "tactics": [], "commands": [
        {"index": 0, "kind": "Lean.Parser.Command.theorem", "name": "t",
         "pos": {"line": 1, "col": 0, "endLine": 1, "endCol": 24}}]}
    with pytest.raises(export.ExportError, match="no proof with steps"):
        export.collect(build_document(trace, source), None, "exact")


def test_the_measured_error_rate_is_stated_for_the_reading_and_the_model_that_wrote_it():
    from prooflens.accuracy import WRONG, caution

    doc = load()
    _, saved = readings(doc)
    saved["model"] = "gemma4:12b (local, via Ollama)"
    made = export.collect(doc, saved, "mathematician")["made"]
    wrong, of = WRONG["mathematician"]
    assert f"one sentence in {round(of / wrong)} that the model wrote about the steps for this reading was wrong ({wrong} of {of})" in made
    assert ("What is given and what is to be proved is put into words by fixed rules, from Lean's record, and so are the steps that bring in something "
            "new, make an assumption or split the proof, and the titles of the parts. What is said of the other steps was written by an AI model") in made
    # A learner of Lean reads the model's sentences for those steps too.
    learner = json.loads(json.dumps(saved).replace('"mathematician"', '"lean_learner"'))
    assert "and so are the titles of the parts. What is said of the steps was written by an AI model" in export.collect(doc, learner, "lean_learner")["made"]
    assert "AI models" in made
    # A title that is cut down says so with "[…]", and then the page says what that is.
    next(iter(next(iter(e for e in saved["theorems"].values() if e.get("subproofs")))["subproofs"].values()))["title"] = r"Proof that $a = [\ldots]$"
    assert "the titles of the parts, where […] stands for what a title leaves out. What is said" in export.collect(doc, saved, "mathematician")["made"]
    # Another model's sentences were not part of that check, and the Exact reading has none.
    assert "has not been measured" in caution("undergraduate", "claude-opus-5-5 (Claude API)")
    assert caution("exact", "gemma4:12b (local, via Ollama)") == ""
    assert "one sentence in" not in export.collect(doc, None, "exact")["made"]


def test_what_fixed_rules_say_of_the_goal_stands_in_a_paragraph_of_its_own():
    doc = load()
    thm = doc.theorems[1]  # and_swap
    items = [{"text": "What is given: $p$ and $q$ are statements. To prove: $p \\land q \\to q \\land p$.", "steps": ["t1"],
              "lines": [0], "fixed": True},
             {"text": "Assume $p \\land q$.", "steps": ["t1.1"], "lines": [1]},
             {"text": "Both halves hold.", "steps": ["t1.2", "t1.3", "t1.4"], "lines": [2, 3, 4]}]
    saved = {"model": "gemma4:12b (local, via Ollama)", "theorems": {thm.id: {
        "findings": [], "subproofs": {"t1": {"title": "Swap", "mathematician": items}}}}}
    data = export.collect(doc, saved, "mathematician")
    assert "\n\nWhat is given: $p$ and $q$ are statements. To prove: $p \\land q \\to q \\land p$.\n\nAssume $p \\land q$. Both halves hold.\n" \
        in export.to_markdown(data)
    assert "\n\nAssume $p \\land q$. Both halves hold." in export.to_latex(data)
    assert ".</p>" in export.to_html(data).split("What is given")[1].split("Assume")[0]


def test_the_signs_of_mathlib_s_notation_have_commands_in_latex():
    """Until 1.7.0 `X ⟶ Y`, `C ⥤ D`, `sᶜ` and 𝟙 came out of the LaTeX export as the numbers of their signs."""
    code = "(f ≫ g : X ⟶ Z) (F : Cᵒᵖ ⥤ D) 𝟙 X ⇑φ ⨆ i, sᶜ G ⧸ H ⟪x, y⟫ 𝔭 𝒜 𝓘 ₗ[R] ℍ n‼ ⁅a, b⁆"
    tex = export._tex_code(code)
    assert "mathrm{U" not in tex and all(ord(ch) < 128 for ch in tex), tex
    for said in (r"\longrightarrow", r"C\ensuremath{^{o}}\ensuremath{^{p}}", r"\ensuremath{\mathbf{1}}", r"\bigsqcup", r"s\ensuremath{^{c}}",
                 r"\big/", r"\langle\!\langle", r"\mathfrak{p}", r"\mathcal{A}", r"\mathcal{I}", r"\ensuremath{_{l}}", r"\mathbb{H}"):
        assert said in tex, (said, tex)
    assert export._tex_char("\U0001F419") == r"\ensuremath{\langle\mathrm{U1F419}\rangle}", "a sign without a command is shown, never dropped"


def test_a_diagram_drawn_in_a_comment_is_drawn_and_not_numbered():
    for write in (export._tex_text, export._tex_code):
        tex = write("X ───> Y │ └──")
        assert "U+" not in tex and r"\mathrm{U" not in tex and tex.count("-{}") == 5
        assert "--" not in tex  # which LaTeX would join into one longer dash


def test_a_raised_sign_in_a_formula_is_raised_once():
    """TeX stops at a second superscript of the same letter ("double superscript")."""
    assert export._tex_math("x⁻¹") == "x^{- 1}" and export._tex_math("x²") == "x^{2} "


def test_what_only_the_page_s_renderer_knows_is_put_in_plain_latex():
    """KaTeX shows \\mathbb{k}, \\mathbb{1}, \\R, \\lt and \\bm. The fonts of amssymb have other signs where k and 1 would be,
    and a document with \\R or \\lt in it does not compile."""
    assert export._tex_math(r"x \in \mathbb{k}") == r"x \in \Bbbk"
    assert export._tex_math(r"\mathbb{1}_A \lt \R, \bm{x} \gt 0") == r"\mathbf{1}_A < \mathbb{R}, \boldsymbol{x} > 0"
    assert export._tex_math(r"\Rightarrow \Re z \in \mathbb{R}") == r"\Rightarrow \Re z \in \mathbb{R}", "longer names stay"
    assert export._tex_math(r"\fint_{s} f \, d\mu") == r"{-}\mkern-17mu\int_{s} f \, d\mu"
    assert set(export._KATEX_ONLY) <= LATEX_COMMANDS
    page = (Path(export.__file__).parent / "viewer.html").read_text(encoding="utf-8")
    assert all(r"'\\fint': '{-}\\mkern-17mu\\int'" in text for text in (page, Path(export.__file__).read_text(encoding="utf-8")))  # KaTeX has none
    # After a line end LaTeX can take "[" for the room to leave there; a line of cases that begins with one is shown as it is.
    cases = r"\begin{cases} a & \text{if } p \\ [\ldots] & \text{otherwise} \end{cases}"
    assert export._tex_math(cases) == cases.replace(r"\\ [", r"\\ {}[")


def test_no_two_signs_look_the_same_by_accident():
    """Signs that share a command are twins that look alike in Lean too."""
    shared = {}
    for sign, said in export._SYMBOLS.items():
        shared.setdefault(said, []).append(sign)
    assert {frozenset(signs) for signs in shared.values() if len(signs) > 1} == set(map(frozenset, SHARED))


SHARED = ["·⬝⋅", "•∙", "✝†", "∆Δ", "⋆✶", "◁◃", "○◯"]
