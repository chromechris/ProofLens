"""Stop means now: the model's answer is dropped and Lean is ended, not waited for."""
import socket
import subprocess
import sys
import threading
import time

import pytest

from prooflens import app, stopping
from prooflens.backends import BackendError, OllamaBackend, WithChecker
from prooflens.explain import explain_document
from prooflens.stopping import Stopped


def after(seconds: float):
    end = time.time() + seconds
    return lambda: time.time() > end


def test_a_program_and_what_it_started_are_ended():
    child = "import subprocess, sys; print('up', flush=True); subprocess.run([sys.executable, '-c', 'import time; time.sleep(60)'])"
    began = time.time()
    with pytest.raises(Stopped):
        stopping.run([sys.executable, "-c", child], after(0.6))
    assert time.time() - began < 10  # the pipes are only let go once the grandchild is gone too


def test_a_program_that_finishes_is_not_disturbed():
    done = stopping.run([sys.executable, "-c", "print('ok ∀')"], lambda: False,
                        env={**__import__("os").environ, "PYTHONIOENCODING": "utf-8"})
    assert (done.returncode, done.stdout.strip()) == (0, "ok ∀")
    assert stopping.run([sys.executable, "-c", "raise SystemExit(3)"]).returncode == 3


@pytest.fixture
def silent_server():
    """Takes a request and never answers, like a model busy with a long one."""
    server = socket.create_server(("127.0.0.1", 0))
    seen = {"hung_up": threading.Event()}

    def serve():
        conn, _ = server.accept()
        while conn.recv(65536):
            pass
        seen["hung_up"].set()

    threading.Thread(target=serve, daemon=True).start()
    yield f"127.0.0.1:{server.getsockname()[1]}", seen
    server.close()


def test_stop_hangs_up_on_the_model_at_once(silent_server, monkeypatch):
    host, seen = silent_server
    monkeypatch.setenv("OLLAMA_HOST", host)
    backend = OllamaBackend("m")
    backend._think = False
    backend.should_stop = after(0.5)
    began = time.time()
    with pytest.raises(Stopped):
        backend.complete("s", "c", [{"role": "user", "content": "x"}], {})
    assert time.time() - began < 5
    assert seen["hung_up"].wait(5)  # Ollama drops a request whose client has gone


def test_a_server_that_is_not_there_is_an_error_and_not_a_stop(monkeypatch):
    with socket.create_server(("127.0.0.1", 0)) as s:
        port = s.getsockname()[1]
    monkeypatch.setenv("OLLAMA_HOST", f"127.0.0.1:{port}")
    backend = OllamaBackend("m")
    backend._think, backend.should_stop = False, lambda: False
    with pytest.raises(BackendError, match="could not reach Ollama"):
        backend.complete("s", "c", [{"role": "user", "content": "x"}], {})


def test_both_models_of_a_pair_hear_the_stop(tmp_path):
    from prooflens.model import Document

    writer, checker = OllamaBackend("w"), OllamaBackend("c")
    stop = lambda: False  # noqa: E731
    doc = Document.__new__(Document)
    doc.theorems, doc.consts = [], {}
    explain_document(doc, tmp_path / "e.json", WithChecker(writer, checker), should_stop=stop)
    assert writer.should_stop is stop and checker.should_stop is stop


def test_stop_while_lean_checks_goes_back_to_the_opening_screen(tmp_path, monkeypatch):
    began = threading.Event()

    def slow_lean(file, out, env=None, should_stop=None, reuse=False, ahead=None):
        began.set()
        while not should_stop():
            time.sleep(0.02)
        raise Stopped()

    monkeypatch.setattr(app, "check", slow_lean)
    monkeypatch.setattr(app, "extractor_is_built", lambda toolchain=None: True)  # as after the first use
    controller = app.Controller(data_dir=tmp_path)
    file = tmp_path / "A.lean"
    file.write_text("theorem a : 1 = 1 := by rfl\n", encoding="utf-8")
    controller.start(str(file))
    assert began.wait(20)
    controller.stop()
    end = time.time() + 5
    while controller.job["state"] == "running" and time.time() < end:
        time.sleep(0.02)
    status = controller.status()["job"]
    assert (status["state"], status["file"], status["stopping"]) == ("idle", None, False)
    controller.start(str(file))  # and the stop is over: the file can be opened again
    assert controller.status()["job"]["stopping"] is False
    controller.stop()
    # Wait for that second reading to end: left running, it would call the stand-ins of later tests.
    end = time.time() + 5
    while controller.job["state"] == "running" and time.time() < end:
        time.sleep(0.02)
    assert controller.job["state"] == "idle"


def test_the_window_fits_the_screen():
    # On its own, so that asking Windows for real pixels does not change this process.
    out = subprocess.run([sys.executable, "-c", "from prooflens.app import window_size; print(*window_size())"],
                         capture_output=True, text=True, check=True).stdout.split()
    assert 600 <= int(out[0]) <= 1440 and 400 <= int(out[1]) <= 920


def test_a_program_the_packaged_app_starts_does_not_inherit_its_dll_folder(tmp_path, monkeypatch):
    if sys.platform != "win32":
        return
    import ctypes

    def folder():
        text = ctypes.create_unicode_buffer(1024)
        ctypes.windll.kernel32.GetDllDirectoryW(1024, text)
        return text.value

    with stopping.launching():
        pass  # not packaged: nothing to do
    monkeypatch.setattr(sys, "_MEIPASS", str(tmp_path), raising=False)
    ctypes.windll.kernel32.SetDllDirectoryW(str(tmp_path))
    try:
        with stopping.launching():
            assert folder() == ""
        assert folder() == str(tmp_path)  # the app itself goes on loading from there
    finally:
        ctypes.windll.kernel32.SetDllDirectoryW(None)
