"""Starting other programs, and stopping work the user no longer wants at once."""
from __future__ import annotations

import subprocess
import sys
import threading
from contextlib import contextmanager

POLL_SECONDS = 0.2


class Stopped(Exception):
    """The user asked for the work to stop. Not an error: whatever was finished is kept."""


_launching = threading.Lock()


@contextmanager
def launching():
    """Around the start of another program. The packaged app has Windows look for DLLs in its
    own folder first, and a program it starts inherits that: Ollama, started from the app, ran
    on the app's copy of the C runtime, and held that file, so that ProofLens could not be
    updated or removed until Ollama was stopped. Off while the program is started."""
    folder = getattr(sys, "_MEIPASS", None)
    if sys.platform != "win32" or folder is None:
        yield
        return
    import ctypes

    with _launching:
        ctypes.windll.kernel32.SetDllDirectoryW(None)
        try:
            yield
        finally:
            ctypes.windll.kernel32.SetDllDirectoryW(folder)


@contextmanager
def when_stopped(should_stop, act):
    """While the block runs, call `act` (once) as soon as `should_stop` says so. It is run on
    a thread of its own, since the block is typically waiting for a program or a server."""
    if should_stop is None:
        yield
        return
    over = threading.Event()

    def watch() -> None:
        while not over.wait(POLL_SECONDS):
            if should_stop():
                act()
                return

    watcher = threading.Thread(target=watch, daemon=True)
    watcher.start()
    try:
        yield
    finally:
        over.set()
        watcher.join(timeout=5)


def end_process(proc: subprocess.Popen) -> None:
    """End a program this process started, and the programs that one started."""
    if proc.poll() is not None:
        return
    if sys.platform == "win32":
        subprocess.run(["taskkill", "/PID", str(proc.pid), "/T", "/F"], capture_output=True,
                       stdin=subprocess.DEVNULL, creationflags=subprocess.CREATE_NO_WINDOW)
    if proc.poll() is None:
        proc.kill()


def run(command: list[str], should_stop=None, **options) -> subprocess.CompletedProcess:
    """`subprocess.run` with its output captured as text, ended early (raising Stopped) when
    `should_stop` says so."""
    with launching():
        proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                encoding="utf-8", errors="replace", stdin=subprocess.DEVNULL, **options)
    with when_stopped(should_stop, lambda: end_process(proc)):
        out, err = proc.communicate()
    if should_stop is not None and should_stop() and proc.returncode != 0:
        raise Stopped()
    return subprocess.CompletedProcess(command, proc.returncode, out, err)
