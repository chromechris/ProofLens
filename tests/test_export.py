"""Checks the documents a reading is exported as, and the pieces of first-run setup, without
Lean, a model or a network."""
import json
import sys
import threading
import zipfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

from prooflens import export, firstrun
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
    assert "in 10" not in data["made"] and "by claude-opus-5-5 (Claude API) instead: in an audit none" in data["made"]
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


def test_the_installer_copies_the_app_and_leaves_other_folders_alone(tmp_path, monkeypatch):
    import setup_app

    package = tmp_path / "ProofLens-win64.zip"
    with zipfile.ZipFile(package, "w") as archive:
        archive.writestr("ProofLens.exe", "the program")
        archive.writestr("_internal/prooflens/app.html", "<html>")
    monkeypatch.setattr(setup_app, "payload", lambda: package)
    said = []
    target = tmp_path / "Programs" / "ProofLens"
    exe = setup_app.install(target, shortcuts=False, registry=False, report=said.append)
    assert exe == target / "ProofLens.exe" and exe.read_text() == "the program"
    assert (target / "_internal" / "prooflens" / "app.html").is_file()
    script = (target / "uninstall.ps1").read_text(encoding="utf-8-sig")
    # `param` must open the script, and only a folder holding the program is ever removed.
    assert script.splitlines()[1] == "param([string]$Target, [switch]$Quiet)"
    assert "if (Test-Path (Join-Path $Target 'ProofLens.exe')) { Remove-Item $Target -Recurse" in script
    assert said[-1] == "Done."
    # Installing again replaces what is there: nothing of the old version is left behind.
    (target / "old-file.txt").write_text("from the version before")
    setup_app.install(target, shortcuts=False, registry=False)
    assert not (target / "old-file.txt").exists() and exe.is_file()
    # A folder with something else in it is refused, not emptied.
    other = tmp_path / "Documents"
    other.mkdir()
    (other / "thesis.tex").write_text("years of work")
    with pytest.raises(setup_app.SetupFailed, match="something other than ProofLens"):
        setup_app.install(other, shortcuts=False, registry=False)
    assert (other / "thesis.tex").read_text() == "years of work"
    assert setup_app.main(["--quiet", "--dir", str(tmp_path / "again"), "--no-shortcuts", "--no-register"]) == 0


@pytest.mark.skipif(sys.platform != "win32", reason="shortcuts and the uninstaller are Windows's")
def test_a_shortcut_points_at_the_program_and_removing_takes_only_the_program_s_folder(tmp_path, monkeypatch):
    import subprocess

    import setup_app

    package = tmp_path / "ProofLens-win64.zip"
    with zipfile.ZipFile(package, "w") as archive:
        archive.writestr("ProofLens.exe", "the program")
    monkeypatch.setattr(setup_app, "payload", lambda: package)
    target = tmp_path / "It's here" / "ProofLens"  # a quote in the path must not break the script
    exe = setup_app.install(target, shortcuts=False, registry=False)
    menu = tmp_path / "Start Menu"
    menu.mkdir()
    setup_app.make_shortcuts(target, desktop=False, folders=[menu])
    read = ("$l = (New-Object -ComObject WScript.Shell).CreateShortcut(" + setup_app._quote(str(menu / "ProofLens.lnk"))
            + "); $l.TargetPath; $l.WorkingDirectory")
    assert setup_app._powershell(read).splitlines() == [str(exe), str(target)]
    # The uninstaller touches nothing outside the copy it removes: not another copy's shortcut,
    # not its entry under Installed apps.
    script = (target / "uninstall.ps1").read_text(encoding="utf-8-sig")
    assert ".TargetPath -eq (Join-Path $Target 'ProofLens.exe'))) { Remove-Item $link }" in script
    assert ".InstallLocation -eq $Target)) { Remove-Item $key -Recurse }" in script

    def remove(folder):
        return subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File",
                               str(target / "uninstall.ps1"), "-Target", str(folder), "-Quiet"],
                              capture_output=True, text=True, timeout=60)

    other = tmp_path / "Documents"
    other.mkdir()
    (other / "thesis.tex").write_text("years of work")
    remove(other)  # told to remove a folder that is not the program's: it must not
    assert (other / "thesis.tex").exists() and exe.exists()
    done = remove(target)
    assert done.returncode == 0, done.stderr
    assert not target.exists() and (other / "thesis.tex").exists()


def test_the_installer_s_window_installs_and_says_so(tmp_path, monkeypatch):
    """The window is built but never shown; its Install button is pressed for it."""
    tk = pytest.importorskip("tkinter")
    from tkinter import ttk

    import setup_app

    target = tmp_path / "Programs" / "ProofLens"
    asked = {}

    def install(where, desktop, report):
        asked.update(where=where, desktop=desktop)
        report("Copying the program…")
        return where / "ProofLens.exe"

    def buttons(widget):
        for child in widget.winfo_children():
            if isinstance(child, ttk.Button):
                yield child
            yield from buttons(child)

    class Hidden(tk.Tk):
        def __init__(self):
            super().__init__()
            self.withdraw()

        def mainloop(self, n=0):
            import time
            {str(b.cget("text")): b for b in buttons(self)}["Install"].invoke()
            deadline = time.monotonic() + 10
            while "Open ProofLens" not in {str(b.cget("text")) for b in buttons(self)}:
                assert time.monotonic() < deadline, "the window never said it was done"
                self.update()
                time.sleep(0.01)
            asked["texts"] = [str(w.cget("text")) for w in self.winfo_children()[0].winfo_children()
                              if isinstance(w, ttk.Label)]
            asked["buttons"] = sorted(str(b.cget("text")) for b in buttons(self))
            self.destroy()

    try:
        Hidden().destroy()
    except tk.TclError:
        pytest.skip("no display to build a window on")
    monkeypatch.setattr(tk, "Tk", Hidden)
    monkeypatch.setattr(setup_app, "install", install)
    monkeypatch.setattr(setup_app, "default_target", lambda: target)
    assert setup_app.main([]) == 0
    assert asked["where"] == target and asked["desktop"] is True
    assert asked["buttons"] == ["Close", "Open ProofLens"]
    assert any(str(target) in text for text in asked["texts"])
    assert "ProofLens is installed. You will find it in the Start menu." in asked["texts"]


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
    real_run = export.subprocess.run

    def returns_at_once(command, **options):
        export.subprocess.Popen([sys.executable, str(late), *command[1:]])
        return real_run([sys.executable, "-c", ""], capture_output=True, text=True)

    monkeypatch.setattr(export, "find_browser", lambda: "browser")
    monkeypatch.setattr(export.subprocess, "run", returns_at_once)
    page = tmp_path / "p.html"
    page.write_text("x", encoding="utf-8")
    export.html_to_pdf(page, tmp_path / "out.pdf")
    assert (tmp_path / "out.pdf").read_bytes().endswith(b"%%EOF")

    monkeypatch.setattr(export, "PDF_WAIT", 0.3)
    monkeypatch.setattr(export.subprocess, "run", lambda command, **o: real_run(
        [sys.executable, "-c", ""], capture_output=True, text=True))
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
    assert f"one sentence in {round(of / wrong)} of this reading was wrong ({wrong} of {of})" in made
    assert "category theory" in made and "AI models" in made
    # Another model's sentences were not part of that check, and the Exact reading has none.
    assert "has not been measured" in caution("undergraduate", "claude-opus-5-5 (Claude API)")
    assert caution("exact", "gemma4:12b (local, via Ollama)") == ""
    assert "one sentence in" not in export.collect(doc, None, "exact")["made"]
