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


_job = None  # the Windows job that programs started by `start` belong to


def _ends_with_us(proc: subprocess.Popen) -> None:
    """Have Windows end `proc`, and what it starts, when this program ends, however that comes
    about: closing the window left Lean at work unseen, and in the way of the next start."""
    global _job
    if sys.platform != "win32":
        return
    import ctypes
    from ctypes import wintypes

    class Limits(ctypes.Structure):  # JOBOBJECT_EXTENDED_LIMIT_INFORMATION
        _fields_ = [("times", ctypes.c_int64 * 2), ("flags", wintypes.DWORD), ("sizes", ctypes.c_size_t * 2),
                    ("active", wintypes.DWORD), ("affinity", ctypes.c_size_t), ("priority", wintypes.DWORD * 2),
                    ("io", ctypes.c_uint64 * 6), ("memory", ctypes.c_size_t * 4)]

    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.CreateJobObjectW.restype = wintypes.HANDLE
    k.CreateJobObjectW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR]
    k.SetInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD]
    k.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
    with _launching:
        if _job is None:
            job, limits = k.CreateJobObjectW(None, None), Limits(flags=0x2000)  # KILL_ON_JOB_CLOSE
            if not job or not k.SetInformationJobObject(job, 9, ctypes.byref(limits), ctypes.sizeof(limits)):
                return  # without it everything works but this
            _job = job  # never closed by us: Windows does it as this program ends
    k.AssignProcessToJobObject(_job, int(proc._handle))


def start(command: list[str], **options) -> subprocess.Popen:
    """Start a program that works for this one and is not to outlive it."""
    with launching():
        proc = subprocess.Popen(command, **options)
    _ends_with_us(proc)
    return proc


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
    proc = start(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                 encoding="utf-8", errors="replace", stdin=subprocess.DEVNULL, **options)
    with when_stopped(should_stop, lambda: end_process(proc)):
        out, err = proc.communicate()
    if should_stop is not None and should_stop() and proc.returncode != 0:
        raise Stopped()
    return subprocess.CompletedProcess(command, proc.returncode, out, err)
