"""A Lean that loads its library before there is a file to check. A small program stands in for
it, which says and does what the extractor does with --wait (lean/Main.lean, `wait`)."""
import json
import os
import re
import subprocess
import sys
import threading
import time
import types
from pathlib import Path

import pytest
from test_app import SAMPLE, controller, wait  # noqa: F401 (fixtures)

from prooflens import ahead as ahead_module
from prooflens import app as app_module
from prooflens import extract, stopping
from prooflens.ahead import GB, Ahead

LEAN = """
import json, pathlib, sys, time
load, read = float(sys.argv[1]), float(sys.argv[2])
line = lambda: sys.stdin.buffer.readline().decode("utf-8").rstrip()
header = line()
time.sleep(load)
print("ready", flush=True)
file, trace = line(), line()
if not trace:
    sys.exit(3)
text = pathlib.Path(file).read_text(encoding="utf-8")
if not text.startswith(header):
    sys.exit(3)
time.sleep(read)
pathlib.Path(trace).write_text(json.dumps({"by": "waiting", "messages": []}), encoding="utf-8")
"""
KEY = ("import Mathlib", "the rest")


@pytest.fixture
def lean(tmp_path, monkeypatch):
    monkeypatch.setattr(ahead_module, "room", lambda: (32 * GB, 32 * GB))
    monkeypatch.setattr(ahead_module, "LOOK_SECONDS", 0.05)
    script = tmp_path / "lean.py"
    script.write_text(LEAN, encoding="utf-8")
    return lambda load=0, read=0: [sys.executable, str(script), str(load), str(read)]


@pytest.fixture
def file(tmp_path):
    path = tmp_path / "Prüfung ℝ.lean"  # the names go to Lean as text, not as arguments
    path.write_text("import Mathlib\n\ntheorem a : 1 = 1 := by rfl\n", encoding="utf-8")
    return path


def gone(proc):
    try:
        proc.wait(timeout=10)
    except subprocess.TimeoutExpired:
        return False
    return True


def test_it_reads_one_file_and_ends(lean, file, tmp_path):
    a = Ahead()
    assert a.start(KEY, lean())
    proc = a._one.proc
    assert a.start(KEY, lean()) and a._one.proc is proc  # one is enough
    assert a._one.loaded.wait(10)
    assert a.take(KEY).read(file, tmp_path / "t.json")
    assert json.loads((tmp_path / "t.json").read_text())["by"] == "waiting"
    assert gone(proc) and a.take(KEY) is None


def test_it_may_be_asked_while_it_still_loads(lean, file, tmp_path):
    a = Ahead()
    a.start(KEY, lean(load=0.5))
    assert a.take(KEY).read(file, tmp_path / "t.json")


def test_what_was_loaded_for_something_else_is_not_used(lean):
    a = Ahead()
    a.start(KEY, lean())
    proc = a._one.proc
    assert a.take(("import Mathlib", "another Mathlib")) is None and gone(proc)
    a.start(KEY, lean())
    proc = a._one.proc
    assert a.start(("import Mathlib.Tactic", "the rest"), lean()) and gone(proc)
    a.let_go()


def test_one_that_has_died_is_not_used(lean):
    a = Ahead()
    a.start(KEY, lean())
    stopping.end_process(a._one.proc)
    assert a.take(KEY) is None


@pytest.mark.parametrize("load, read", [(30, 0), (0, 30)])
def test_stop_ends_it_at_once(lean, file, tmp_path, load, read):
    a = Ahead()
    a.start(KEY, lean(load, read))
    one, stop = a.take(KEY), threading.Event()
    threading.Timer(0.5, stop.set).start()
    began = time.monotonic()
    with pytest.raises(stopping.Stopped):
        one.read(file, tmp_path / "t.json", stop.is_set)
    assert time.monotonic() - began < 8 and gone(one.proc)


def test_it_is_only_begun_and_kept_up_where_there_is_room(lean, monkeypatch):
    a = Ahead()
    for there in ((3 * GB, 32 * GB), (32 * GB, 17 * GB), None):
        monkeypatch.setattr(ahead_module, "room", lambda: there)
        assert not a.start(KEY, lean()) and a._one is None
    monkeypatch.setattr(ahead_module, "room", lambda: (32 * GB, 32 * GB))
    a.start(KEY, lean())
    proc = a._one.proc
    time.sleep(0.3)
    assert proc.poll() is None
    monkeypatch.setattr(ahead_module, "room", lambda: (1 * GB, 32 * GB))  # another program needs it
    assert gone(proc) and a.take(KEY) is None


def test_it_is_let_go_when_no_file_comes_and_when_the_window_closes(lean, monkeypatch):
    monkeypatch.setattr(ahead_module, "UNUSED_SECONDS", 0.3)
    a = Ahead()
    a.start(KEY, lean())
    assert gone(a._one.proc)
    monkeypatch.setattr(ahead_module, "UNUSED_SECONDS", 1800)
    a.start(KEY, lean(load=30))
    proc = a._one.proc
    a.let_go(for_good=True)
    assert gone(proc) and not a.start(KEY, lean())  # also if it was only being prepared then


def test_a_file_that_comes_as_it_is_being_let_go_is_still_read(lean, file, tmp_path):
    """After a night asleep the half hour is long over when the window is used again."""
    a = Ahead()
    a.start(KEY, lean(read=0.5))
    one = a.take(KEY)
    assert not one.claim()  # what looks after it comes too late to end it
    assert one.read(file, tmp_path / "t.json")
    a.start(KEY, lean())
    assert a._one.claim() and a.take(KEY) is None  # and the other way round


def test_there_is_room_to_be_told_on_this_computer():
    free, promisable = ahead_module.room()
    assert 0 < free < 2 ** 45 and 0 < promisable < 2 ** 45


# --- in a check ----------------------------------------------------------------------------------

@pytest.fixture
def mathlib(tmp_path, monkeypatch):
    """A Mathlib folder, and a Lean that is started for the file."""
    root = tmp_path / "mathlib"
    root.mkdir()
    exe = tmp_path / "x.exe"
    exe.write_bytes(b"x")
    monkeypatch.setattr(extract, "build_extractor", lambda *a: exe)
    monkeypatch.setattr(extract, "_lake_env", lambda: ("lake", dict(os.environ)))
    monkeypatch.setattr(extract, "_workspace_env", lambda *a: (dict(os.environ), "state"))
    ran = []

    def run(command, *rest, **options):
        ran.append(command)
        Path(command[2]).write_text(json.dumps({"by": "ordinary", "messages": []}), encoding="utf-8")
        return types.SimpleNamespace(returncode=0, stdout="", stderr="")

    monkeypatch.setattr(extract.stopping, "run", run)
    env = extract.LeanEnv("mathlib", root, "leanprover/lean4:v4.36.0")
    return types.SimpleNamespace(env=env, ran=ran, key=lambda header: extract._ahead_key(header, env, exe, "state", extract.library_mark(env)))


def test_a_check_uses_the_waiting_lean_and_goes_the_ordinary_way_if_it_will_not(lean, file, tmp_path, mathlib):
    a, trace = Ahead(), tmp_path / "out" / "trace.json"
    a.start(mathlib.key("import Mathlib"), lean())
    assert extract.extract(file, trace, mathlib.env, ahead=a)["by"] == "waiting" and not mathlib.ran
    assert extract.extract(file, trace, mathlib.env, ahead=a)["by"] == "ordinary"  # it reads one file only
    # What Lean finds in the header counts, whatever was made of it here.
    file.write_text("/- first\n-/\nimport Mathlib\n", encoding="utf-8")
    a.start(mathlib.key("import Mathlib"), lean())
    assert extract.extract(file, trace, mathlib.env, ahead=a)["by"] == "ordinary" and len(mathlib.ran) == 2


def test_a_library_compiled_again_in_its_folder_is_loaded_again(lean, file, tmp_path, mathlib):
    """Its version stays the same. The Lean that waited had the old one, and said "proved"."""
    built = mathlib.env.root / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Foo.olean"
    built.parent.mkdir(parents=True)
    built.write_bytes(b"one")
    a, trace = Ahead(), tmp_path / "out" / "trace.json"
    check = lambda: extract.extract(file, trace, mathlib.env, reuse=True, ahead=a)["by"]  # noqa: E731
    a.start(mathlib.key("import Mathlib"), lean())
    assert check() == "waiting" and check() == "waiting" and not mathlib.ran  # the second from what was kept
    a.start(mathlib.key("import Mathlib"), lean())
    built.write_bytes(b"two")
    assert check() == "ordinary" and check() == "ordinary" and len(mathlib.ran) == 1
    built.write_bytes(b"six")  # what was kept does not hold either
    assert check() == "ordinary" and len(mathlib.ran) == 2


def test_what_lean_said_is_not_kept_if_the_library_changed_meanwhile(file, tmp_path, mathlib, monkeypatch):
    marks = iter(["a", "b", "b", "b"])
    monkeypatch.setattr(extract, "library_mark", lambda env: next(marks))
    assert "checkedWith" not in extract.extract(file, tmp_path / "t.json", mathlib.env, reuse=True)
    assert "checkedWith" in extract.extract(file, tmp_path / "t.json", mathlib.env, reuse=True)


@pytest.mark.parametrize("code, said, trace, told", [
    (0xC0000409, "libc++abi: terminating due to uncaught exception of type std::bad_alloc", None, "ran out of memory.*about 8 GB"),
    (-1, "", None, "broke off before.*ended with code 0xffffffff"),
    (0, "", {"importError": "failed to read file '{there}'"}, "could not load a file that is there.*short of memory"),
    (0, "", {"importError": "failed to read file 'C:\\nowhere.olean'"}, "could not load what this file imports")])
def test_a_shortage_of_memory_is_called_that(file, tmp_path, mathlib, monkeypatch, code, said, trace, told):
    """As Lean ends, or what it says, under a limit: nothing in it speaks of memory to a user."""
    def run(command, *rest, **options):
        if trace:
            Path(command[2]).write_text(json.dumps({"importError": trace["importError"].replace("{there}", str(file))}), encoding="utf-8")
        return types.SimpleNamespace(returncode=code, stdout="", stderr=said)

    monkeypatch.setattr(extract.stopping, "run", run)
    with pytest.raises(extract.ExtractError) as failed:
        extract.extract(file, tmp_path / "t.json", mathlib.env)
    assert re.search(told, str(failed.value), re.S)


def test_nothing_is_downloaded_in_the_background(tmp_path, monkeypatch):
    """elan fetches a Lean version that is not there as soon as anything asks for it."""
    (tmp_path / "w").mkdir()
    (tmp_path / "w/lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    (tmp_path / "elan/toolchains").mkdir(parents=True)
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    monkeypatch.setattr(extract, "mathlib_ready", lambda: True)
    monkeypatch.setattr(extract, "mathlib_dir", lambda: tmp_path / "w")
    monkeypatch.setattr(extract, "build_extractor", lambda *a: pytest.fail("Lean was asked for"))
    assert not extract.load_ahead(Ahead())
    (tmp_path / "elan/toolchains/leanprover--lean4---v4.36.0").mkdir()
    assert extract._lean_is_here("leanprover/lean4:v4.36.0")


def test_the_header_is_the_imports_on_one_line(file):
    assert extract.header_of(file) == "import Mathlib"
    file.write_text("/- x -/\nmodule\n\npublic  import Mathlib.Data.Nat.Basic\nimport all Mathlib.Tactic -- y\n", encoding="utf-8")
    assert extract.header_of(file) == "module public import Mathlib.Data.Nat.Basic import all Mathlib.Tactic"


def test_the_window_has_the_library_loaded_for_the_next_file(controller, file, tmp_path, monkeypatch):  # noqa: F811
    asked = []
    monkeypatch.setattr(app_module, "load_ahead", lambda ahead, header: asked.append(header))
    monkeypatch.setattr(app_module, "resolve_env", lambda f: extract.LeanEnv("mathlib", tmp_path, "leanprover/lean4:v4.36.0"))
    controller.load_ahead()
    trace, text = app_module.check(SAMPLE, tmp_path / "x" / "t.json")
    monkeypatch.setattr(app_module, "check", lambda *a, **k: (trace, text))
    file.write_text("import Mathlib.Tactic\n", encoding="utf-8")
    controller.start(str(file))
    assert wait(controller)["state"] == "done"
    end = time.monotonic() + 5
    while len(asked) < 2 and time.monotonic() < end:
        time.sleep(0.02)
    assert asked == ["import Mathlib", "import Mathlib.Tactic"]
    assert json.loads((controller.data_dir / "settings.json").read_text(encoding="utf-8"))["imports"] == "import Mathlib.Tactic"


def test_closing_the_window_ends_the_waiting_lean(controller, lean, monkeypatch):  # noqa: F811
    monkeypatch.setattr(app_module, "let_go_of_models", lambda: None)
    controller.ahead.start(KEY, lean(load=30))
    proc = controller.ahead._one.proc
    controller.close()
    assert gone(proc)


# --- what Lake says of a workspace ---------------------------------------------------------------

@pytest.fixture
def workspace(tmp_path, monkeypatch):
    monkeypatch.setenv("LOCALAPPDATA", str(tmp_path / "data"))
    (tmp_path / "data").mkdir()
    root, sysroot = tmp_path / "w", tmp_path / "sys"
    (root / ".lake/packages/mathlib/.git").mkdir(parents=True)
    (root / ".lake/packages/mathlib/.git/HEAD").write_text("abc\n")
    (root / "lake-manifest.json").write_text("{}")
    (sysroot / "bin").mkdir(parents=True)
    (sysroot / "bin/lean.exe").write_bytes(b"")
    w = types.SimpleNamespace(root=root, sysroot=sysroot, asked=0, code=0, env={"PATH": "C:\\mine", "ELAN_HOME": str(tmp_path)})

    def run(command, *rest, **options):
        assert command == ["lake", "env"]
        w.asked += 1
        return types.SimpleNamespace(returncode=w.code, stderr="", stdout=(
            f"LEAN_SYSROOT={sysroot}\nLEAN_PATH={root}\\a;{root}\\b\nLAKE_CACHE_KEY=\nPATH={sysroot}\\bin;C:\\mine\n"))

    monkeypatch.setattr(extract.stopping, "run", run)
    w.get = lambda: extract._workspace_env(root, "lake", w.env)
    return w


def test_lake_is_asked_again_only_when_something_changed(workspace):
    w = workspace
    first, state = w.get()
    assert first["PATH"] == f"{w.sysroot}\\bin;C:\\mine" and "LAKE_CACHE_KEY" not in first
    w.env["PATH"] = "C:\\other"  # not Lake's business, and not remembered as if it were
    again, same = w.get()
    assert again["PATH"] == f"{w.sysroot}\\bin;C:\\other" and same == state and w.asked == 1
    w.env["PATH"] = "C:\\mine"
    for n, change in enumerate([
            lambda: (w.root / "lake-manifest.json").write_text('{"packages": []}'),
            lambda: (w.root / ".lake/packages/mathlib/.git/HEAD").write_text("def\n"),
            lambda: (w.root / "lean-toolchain").write_text("leanprover/lean4:v4.37.0"),
            lambda: w.env.update(LEAN_PATH="x"),
            lambda: (extract.app_data_dir() / "lean-env.json").write_text("{dam")], start=2):
        change()
        assert w.get() is not None and w.asked == n
        w.get()
        assert w.asked == n


def test_an_answer_of_lake_that_is_no_use_is_not_kept(workspace):
    w = workspace
    w.code = 1
    assert w.get() is None and w.get() is None and w.asked == 2
    w.code = 0
    assert w.get() is not None
    (w.sysroot / "bin/lean.exe").unlink()  # that Lean was removed since
    assert w.get() is None and w.asked == 4


# --- the compiled extractor the app comes with ---------------------------------------------------

@pytest.fixture
def shipped(tmp_path, monkeypatch):
    source, folder, made = tmp_path / "lean", tmp_path / "work", tmp_path / "lean/compiled"
    made.mkdir(parents=True)
    folder.mkdir()
    for name in extract.EXTRACTOR_SOURCES:
        for where in (source, folder):
            (where / name).write_text("source", encoding="utf-8")
    (made / "prooflens-extract.exe").write_bytes(b"compiled")
    (made / "lake-manifest.json").write_text("{}")
    monkeypatch.setattr(extract, "SHIPPED", made)
    monkeypatch.setattr(extract, "extractor_dir", lambda toolchain: folder)
    monkeypatch.setattr(extract, "_lake_env", lambda: ("lake", {}))
    monkeypatch.setattr(extract, "_workspace_env", lambda *a: ({}, "state"))
    s = types.SimpleNamespace(folder=folder, made=made, code=2, built=0)
    s.mark = lambda: (made / extract.BUILT_FROM).write_text(
        extract._built_mark(made / "prooflens-extract.exe", made, source), encoding="utf-8")
    s.mark()

    def run(command, *rest, **options):
        if command == ["lake", "build"]:
            s.built += 1
            exe = folder / ".lake/build/bin/prooflens-extract.exe"
            assert not exe.exists()  # nothing of the one that did not run is left
            exe.parent.mkdir(parents=True, exist_ok=True)
            exe.write_bytes(b"compiled here")
            return types.SimpleNamespace(returncode=0, stdout="", stderr="")
        return types.SimpleNamespace(returncode=s.code, stdout="", stderr="")

    monkeypatch.setattr(extract.stopping, "run", run)
    return s


def test_the_extractor_that_came_with_the_app_is_put_in_place(shipped):
    exe = extract.build_extractor(extract.DEFAULT_TOOLCHAIN)
    assert exe.read_bytes() == b"compiled" and shipped.built == 0 and extract.extractor_is_built()
    assert not (shipped.folder / ".lake" / extract.UNFINISHED).exists()


def test_it_is_compiled_here_if_the_one_that_came_does_not_run_or_is_not_the_right_one(shipped):
    shipped.code = 0xC0000135  # a DLL is missing
    assert extract.build_extractor(extract.DEFAULT_TOOLCHAIN).read_bytes() == b"compiled here"
    assert shipped.built == 1 and extract.extractor_is_built()


@pytest.mark.parametrize("wrong", ["source", "damaged", "toolchain", "none"])
def test_an_extractor_that_is_not_for_this_is_not_used(shipped, wrong):
    if wrong == "source":
        (shipped.folder / "Main.lean").write_text("another source", encoding="utf-8")
    elif wrong == "damaged":
        (shipped.made / "prooflens-extract.exe").write_bytes(b"\0" * 8)
    elif wrong == "none":
        (shipped.made / extract.BUILT_FROM).unlink()
    toolchain = "leanprover/lean4:v4.30.0" if wrong == "toolchain" else extract.DEFAULT_TOOLCHAIN
    assert extract.build_extractor(toolchain).read_bytes() == b"compiled here" and shipped.built == 1
