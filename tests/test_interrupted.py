"""What a sudden end leaves behind: the app closed or killed, the computer gone down while a file
was being saved, a second window on the same file, a file that changes under ProofLens's eyes."""
import json
import subprocess
import sys
import threading
import time
import types

import pytest

from prooflens import app as app_module
from prooflens import export, extract, safely, stopping
from prooflens.app import Controller, Settings
from prooflens.backends import OllamaBackend
from prooflens.explain import AUDIENCES, ExplainError, explain_document, missing_parts, saved_readings, valid_cached
from test_app import SAMPLE, FakeModel, controller, page_data, run, server, call, wait  # noqa: F401

quiet = lambda event: None  # noqa: E731


# --- saving ------------------------------------------------------------------------------------

def test_a_file_is_as_it_was_or_whole(tmp_path, monkeypatch):
    file = tmp_path / "saved.json"
    safely.write_text(file, "first ∀\n")
    monkeypatch.setattr(safely.os, "replace", lambda a, b: (_ for _ in ()).throw(OSError("power gone")))
    with pytest.raises(OSError):
        safely.write_text(file, "second")
    assert file.read_text(encoding="utf-8") == "first ∀\n" and [p.name for p in tmp_path.iterdir()] == ["saved.json"]


def test_a_file_can_be_read_while_it_is_being_replaced(tmp_path):
    file, data, stop, refused = tmp_path / "page.html", b"x" * 300_000, threading.Event(), []
    file.write_bytes(data)

    def read():
        while not stop.is_set():
            try:
                assert safely.read_bytes(file) == data
            except Exception as e:
                refused.append(e)
            stop.wait(0.001)  # two that never let go of the file could hold it for good on a busy computer

    readers = [threading.Thread(target=read, daemon=True) for _ in range(2)]
    for t in readers:
        t.start()
    try:
        for _ in range(40):
            safely.write_bytes(file, data, last=False)
    finally:
        stop.set()
    for t in readers:
        t.join()
    assert not refused


def test_a_part_that_has_not_changed_is_not_brought_up_to_date_again(controller, monkeypatch):
    """The page is made anew after every part that is written. In a long file nearly all is as it was."""
    from prooflens import explain
    assert run(controller)["state"] == "done"
    doc, path, looked = controller.doc, controller.out / "explanations.json", []
    now = lambda: json.dumps(valid_cached(doc, path)["theorems"], sort_keys=True)  # noqa: E731
    first = now()
    monkeypatch.setattr(explain, "sheet", lambda *a, real=explain.sheet: looked.append(a[1].id) or real(*a))
    tid, part = next((tid, sid) for tid, t in valid_cached(doc, path)["theorems"].items() for sid in t["subproofs"])
    valid_cached(doc, path)["theorems"][tid]["subproofs"][part]["mathematician"].clear()
    assert now() == first and not looked  # what a caller does with it is no concern of the next one

    saved = json.loads(path.read_text(encoding="utf-8"))
    items = saved["theorems"][tid]["subproofs"][part]["mathematician"]
    said = next(i for i in items if not i.get("exact") and not i.get("fixed"))
    said["text"] = "Now $x_9 + y_9 = z_9$ follows."
    path.write_text(json.dumps(saved), encoding="utf-8")
    assert now() != first and looked == [part]  # that one part, and by today's rules
    texts = [i["text"] for i in valid_cached(doc, path)["theorems"][tid]["subproofs"][part]["mathematician"]]
    assert not any("x_9" in t for t in texts) and looked == [part]


@pytest.mark.parametrize("left", [b"", b"\0" * 400, b'{"theorems": {"t0": {"subpro', b"[1, 2]", b'{"theorems": 3}'])
def test_damaged_readings_are_put_aside_and_the_file_still_opens(controller, left):
    assert run(controller)["state"] == "done"
    saved = next(controller.data_dir.glob("cache/*/explanations.json"))
    saved.write_bytes(left)
    controller._let_go()
    again = Controller(controller.data_dir)
    again.backend = lambda: controller.model
    job = run(again)
    assert job["state"] == "done" and page_data(again)["explanations"]
    (aside,) = saved.parent.glob("explanations (damaged *")
    assert aside.read_bytes() == left and str(aside) in job["notice"] and "written again" in job["notice"]
    assert run(again)["notice"] is None  # said once


def test_damaged_settings_do_not_keep_the_app_from_starting(tmp_path):
    (tmp_path / "settings.json").write_bytes(b"\0" * 50)
    settings = Settings(tmp_path / "settings.json")
    settings.remember("A.lean")
    assert Settings(tmp_path / "settings.json").data["recent"] == ["A.lean"]


def test_the_user_is_told_once_that_the_settings_are_new_ones(controller):
    controller.settings.path.write_bytes(b"\0" * 50)
    again = Controller(controller.data_dir)
    again.backend = lambda: controller.model
    assert "settings could not be read" in run(again)["notice"]
    assert run(again)["notice"] is None


def test_two_windows_keep_each_others_settings(tmp_path):
    one, two = Settings(tmp_path / "s.json"), Settings(tmp_path / "s.json")
    one.data["model"] = "other:1b"
    one.remember("One.lean")
    two.data["claudeLimit"] = 2.0
    two.remember("Two.lean")
    saved = Settings(tmp_path / "s.json").data
    assert (saved["model"], saved["claudeLimit"], saved["recent"]) == ("other:1b", 2.0, ["Two.lean", "One.lean"])
    one.data["model"] = Settings(tmp_path / "none.json").data["model"]  # and back again
    one.save()
    assert Settings(tmp_path / "s.json").data["model"] == one.data["model"]


# --- an older reading and its replacement --------------------------------------------------------

class Dies(FakeModel):
    """Answers `good` requests and is gone from then on."""

    def __init__(self, good):
        super().__init__()
        self.good = good

    def complete(self, *asked):
        if self.calls >= self.good:
            raise app_module.BackendError("could not reach Ollama")
        return super().complete(*asked)


def sample():
    from prooflens.model import build_document
    trace = json.loads((SAMPLE.parent.parent / "tests/fixtures/Basics.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, SAMPLE.read_text(encoding="utf-8"))


@pytest.mark.parametrize("good", [0, 1, 4, 9])
def test_an_older_reading_stays_until_the_new_one_is_there(tmp_path, good):
    doc, out = sample(), tmp_path / "explanations.json"
    explain_document(doc, out, FakeModel(), report=quiet)
    texts = lambda: {(t, s, a) for t, e in saved_readings(out)[0]["theorems"].items()  # noqa: E731
                     for s, part in e["subproofs"].items() for a in AUDIENCES if a in part}
    before = texts()
    ids = [t.id for t in doc.theorems]
    with pytest.raises(ExplainError):
        explain_document(doc, out, Dies(good), report=quiet, force=True, only=ids, audiences=["mathematician"])
    assert texts() == before
    left = [m for t in doc.theorems if t.root for m in missing_parts(saved_readings(out)[0]["theorems"].get(t.id), t, ["mathematician"])]
    assert left  # and what was not reached is still to be written anew
    explain_document(doc, out, FakeModel(), report=quiet)
    assert texts() == before and not any("anew" in e for e in saved_readings(out)[0]["theorems"].values())


# --- the Lean reader -----------------------------------------------------------------------------

@pytest.fixture
def lean(tmp_path, monkeypatch):
    """A stand-in for `lake build` in ProofLens's own folder: `says` what each run comes to."""
    monkeypatch.setattr(extract, "app_data_dir", lambda: tmp_path)
    monkeypatch.setattr(extract, "_lake_env", lambda: ("lake", {}))
    monkeypatch.setattr(extract.sys, "frozen", True, raising=False)
    made = types.SimpleNamespace(runs=[], says=lambda n, clean: (0, ""), folder=extract.extractor_dir(extract.DEFAULT_TOOLCHAIN))
    build = made.folder / ".lake" / "build"

    def lake(command, should_stop=None, **options):
        clean = not build.exists()
        made.runs.append(clean)
        code, said = made.says(len(made.runs), clean)
        (build / "bin").mkdir(parents=True, exist_ok=True)
        (build / "half").write_text("x")
        if code == 0:
            (build / "bin" / "prooflens-extract.exe").write_bytes(b"compiled")
            (made.folder / "lake-manifest.json").write_text("{}")
        return types.SimpleNamespace(returncode=code, stdout="", stderr=said)

    monkeypatch.setattr(extract.stopping, "run", lake)
    return made


def build(toolchain=extract.DEFAULT_TOOLCHAIN):
    return extract.build_extractor(toolchain)


def test_a_build_cut_short_is_begun_again_from_nothing(lean, monkeypatch):
    whole = extract.stopping.run

    def killed(command, should_stop=None, **options):
        whole(command, should_stop, **options)
        raise KeyboardInterrupt

    monkeypatch.setattr(extract.stopping, "run", killed)
    with pytest.raises(KeyboardInterrupt):
        build()
    assert not extract.extractor_is_built()
    monkeypatch.setattr(extract.stopping, "run", whole)
    build()
    assert lean.runs == [True, True] and extract.extractor_is_built()
    build()
    assert len(lean.runs) == 2  # nothing left to do


@pytest.mark.parametrize("name", [".lake/build/bin/prooflens-extract.exe", "lake-manifest.json"])
def test_a_file_emptied_by_a_loss_of_power_is_noticed(lean, name):
    build()
    file = lean.folder / name
    file.write_bytes(bytes(file.stat().st_size))
    assert not extract.extractor_is_built()
    assert build().read_bytes() == b"compiled" and lean.runs == [True, True] and extract.extractor_is_built()


def test_leftovers_that_stand_in_the_way_are_cleared_once(lean):
    (lean.folder / ".lake/build").mkdir(parents=True)
    lean.says = lambda n, clean: (0, "") if clean else (1, "error: build failed")
    build()
    assert lean.runs == [False, True]


def test_an_unsupported_version_is_named_only_where_that_is_the_cause(lean, monkeypatch):
    lean.says = lambda n, clean: (1, "error: Main.lean:12:4: unknown identifier 'foo'")
    with pytest.raises(extract.ExtractError, match="may not support this version yet"):
        build("leanprover/lean4:v4.99.0")
    for toolchain, said in ((extract.DEFAULT_TOOLCHAIN, "error: Main.lean:12:4: unknown"), (extract.DEFAULT_TOOLCHAIN, "error: build failed"),
                            ("leanprover/lean4:v4.99.0", "error: could not download file")):
        lean.says = lambda n, clean: (1, said)
        with pytest.raises(extract.ExtractError) as e:
            build(toolchain)
        assert "support" not in str(e.value) and said in str(e.value) and "Open the file again" in str(e.value)


def test_a_mathlib_download_cut_short_is_not_taken_for_whole(tmp_path, monkeypatch):
    monkeypatch.setenv("PROOFLENS_MATHLIB_DIR", str(tmp_path))
    monkeypatch.setattr(extract, "_lake_env", lambda: ("lake", {}))
    olean = tmp_path / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
    code = 1

    def fetch(command, *rest):
        olean.parent.mkdir(parents=True, exist_ok=True)
        olean.write_bytes(b"")
        return code

    monkeypatch.setattr(extract, "_run_streaming", fetch)
    with pytest.raises(extract.ExtractError):
        extract.setup_mathlib()
    assert olean.exists() and not extract.mathlib_ready()
    code = 0
    extract.setup_mathlib()
    assert extract.mathlib_ready()
    code = 1  # looking for a newer copy fails: the one that is there still works
    with pytest.raises(extract.ExtractError):
        extract.setup_mathlib()
    assert extract.mathlib_ready()


def test_programs_end_with_the_one_that_started_them(tmp_path):
    child = "import time; print('up', flush=True); time.sleep(60)"
    parent = ("import subprocess, sys, time; from prooflens import stopping; "
              f"p = stopping.start([sys.executable, '-c', {child!r}], stdout=subprocess.PIPE); p.stdout.readline(); "
              "print(p.pid, flush=True); time.sleep(60)")
    proc = subprocess.Popen([sys.executable, "-c", parent], stdout=subprocess.PIPE, text=True, cwd=SAMPLE.parent.parent)
    pid = proc.stdout.readline().strip()
    proc.kill()  # as from the Task Manager: nothing in it can tidy up
    proc.wait()
    end = time.time() + 10
    while (there := pid in subprocess.run(["tasklist", "/FI", f"PID eq {pid}"], capture_output=True, text=True).stdout) \
            and time.time() < end:
        time.sleep(0.1)
    assert pid and not there


def test_an_ollama_that_prooflens_started_ends_with_the_last_window():
    """Two programs join the job of one name; what the first starts lives until both are gone."""
    child = "import time; time.sleep(60)"
    name = f"ProofLens-test-{time.time_ns()}"
    window = ("import subprocess, sys, time; from prooflens import stopping; stopping.join(%r); "
              "p = stopping.start([sys.executable, '-c', %r], %r) if sys.argv[1] == 'starts' else None; "
              "print(p.pid if p else 0, flush=True); time.sleep(60)" % (name, child, name))
    one, two = (subprocess.Popen([sys.executable, "-c", window, w], stdout=subprocess.PIPE, text=True,
                                 cwd=SAMPLE.parent.parent) for w in ("starts", "joins"))
    pid = int(one.stdout.readline())
    two.stdout.readline()
    there = lambda: str(pid) in subprocess.run(["tasklist", "/FI", f"PID eq {pid}"],  # noqa: E731
                                               capture_output=True, text=True).stdout
    one.kill()
    one.wait()
    time.sleep(0.5)
    assert there()  # the second window still needs it
    two.kill()
    two.wait()
    end = time.time() + 10
    while there() and time.time() < end:
        time.sleep(0.1)
    assert not there()


@pytest.mark.parametrize("ours", [False, True])
def test_closing_takes_the_model_out_of_an_ollama_that_stays(controller, monkeypatch, ours):
    asked = []
    monkeypatch.setattr(OllamaBackend, "used", {("http://127.0.0.1:11434", "m:1b"), ("http://192.0.2.1:11434", "m:1b")})
    monkeypatch.setattr(OllamaBackend, "_request", lambda self, path, payload=None, timeout=0: asked.append((path, payload)) or {})
    monkeypatch.setattr(app_module.stopping, "at_work", lambda name: 1 if ours else 0)
    controller.close()
    assert asked == ([] if ours else [("/api/generate", {"model": "m:1b", "keep_alive": 0})])  # none on another computer


def test_closing_while_the_model_writes_tells_it_to_stop_first(controller, monkeypatch):
    class Slow(FakeModel):
        def complete(self, *asked):
            while not controller._stop.is_set():
                time.sleep(0.01)
            raise stopping.Stopped()

    states = []
    controller.model = Slow()
    monkeypatch.setattr(app_module, "let_go_of_models", lambda: states.append(controller.job["state"]))
    controller.start(str(SAMPLE))
    time.sleep(0.5)
    controller.close()
    assert states == ["stopped"]


# --- a second window -----------------------------------------------------------------------------

def test_a_file_open_in_one_window_is_not_written_by_another(controller):
    assert run(controller)["state"] == "done"
    other = Controller(controller.data_dir)
    other.backend = lambda: controller.model
    job = run(other)
    assert job["state"] == "error" and "open in another ProofLens window" in job["error"]
    assert run(controller)["state"] == "done"  # the first may open it again itself
    controller._let_go()
    assert run(other)["state"] == "done"


# --- the file itself -----------------------------------------------------------------------------

def test_leans_record_is_never_put_beside_another_text(tmp_path, monkeypatch):
    file, trace = tmp_path / "A.lean", tmp_path / "out" / "trace.json"
    file.write_text("theorem a : 1 = 1 := by rfl\n", encoding="utf-8")
    monkeypatch.setattr(extract, "build_extractor", lambda *a: tmp_path / "x.exe")
    monkeypatch.setattr(extract, "_lake_env", lambda: ("lake", {}))
    edits = ["-- saved while Lean read it\ntheorem a : 1 = 1 := by rfl\n"]

    def lean_reads(command, *rest, **options):
        trace.write_text(json.dumps({"messages": [], "read": file.read_text(encoding="utf-8")}), encoding="utf-8")
        if edits:
            file.write_text(edits.pop(0), encoding="utf-8")
        return types.SimpleNamespace(returncode=0, stdout="", stderr="")

    monkeypatch.setattr(extract.stopping, "run", lean_reads)
    seen, text = extract.check(file, trace, reuse=True)
    assert seen["read"] == text and text.startswith("-- saved while")
    edits += [f"-- {n}\n" for n in range(9)]
    with pytest.raises(extract.ExtractError, match="was changed each time"):
        extract.check(file, trace)
    file.unlink()
    with pytest.raises(extract.ExtractError, match="no longer there"):
        extract.check(file, trace)


def test_the_window_is_told_when_the_open_file_changes_or_goes(controller, tmp_path):
    file = tmp_path / "Mine.lean"
    file.write_bytes(SAMPLE.read_bytes())
    real = app_module.check
    app_module.check = lambda *a, **k: ((r := real(*a, **k))[0] | {"sourceHash": extract.hashlib.sha256(file.read_bytes()).hexdigest()}, r[1])
    try:
        controller.start(str(file))
        wait(controller)
    finally:
        app_module.check = real
    now = lambda: controller.status()["job"]["fileNow"]  # noqa: E731
    assert now() == ""
    file.write_text("theorem other : 1 = 1 := by rfl\n", encoding="utf-8")
    assert now() == "changed"
    file.unlink()
    assert now() == "gone"
    file.write_bytes(SAMPLE.read_bytes())
    assert now() == ""


# --- documents -----------------------------------------------------------------------------------

@pytest.mark.parametrize("kind", ["pdf", "html"])
def test_an_earlier_document_stays_until_the_new_one_is_whole(tmp_path, monkeypatch, kind):
    target = tmp_path / f"doc.{kind}"
    target.write_text("the earlier one", encoding="utf-8")

    def broken(*args, **options):
        raise export.ExportError("the browser was ended")

    monkeypatch.setattr(export, "html_to_pdf", broken)
    monkeypatch.setattr(export, "to_html", broken if kind == "html" else export.to_html)
    with pytest.raises(export.ExportError):
        export.export(sample(), None, "exact", kind, target)
    assert target.read_text(encoding="utf-8") == "the earlier one"


def test_a_document_that_is_open_elsewhere_is_said_to_be(tmp_path, monkeypatch):
    monkeypatch.setattr(export.safely, "write_text", lambda *a: (_ for _ in ()).throw(PermissionError(13, "denied")))
    with pytest.raises(export.ExportError, match="open in another program"):
        export.export(sample(), None, "exact", "md", tmp_path / "doc.md")
