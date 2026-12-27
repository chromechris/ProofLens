"""Having Lean load a library before there is a file to check.

Nearly all the time of a small check goes into loading Mathlib: about 45 seconds, whatever the
file. So a Lean is started in the background, loads what the last file imported, and waits. The
next file that imports exactly that is read by it at once. It reads one file and ends, as a Lean
started for the file would: nothing of one file is there when the next is read.

Whether the file's imports are the ones that were loaded is decided by Lean, from its own reading
of the header. Whenever anything is not as expected, the file is checked in the ordinary way.

What a waiting Lean holds is mostly Mathlib's files, mapped: Windows takes that memory back when
another program needs it, and about 400 MB remain. Windows also sets 8 GB aside on paper, so it is
only done, and only kept up, where there is room to spare: always enough for one more Lean, which
another window may need at any moment."""
from __future__ import annotations

import subprocess
import sys
import threading
import time
from pathlib import Path

from . import stopping

GB = 2 ** 30
ROOM_TO_START = (6 * GB, 18 * GB)  # free memory, and what Windows can still promise to programs
ROOM_TO_STAY = (2 * GB, 9 * GB)
UNUSED_SECONDS = 30 * 60  # then it is let go; Mathlib's files are likely still in memory after that
LOOK_SECONDS = 15


def room() -> tuple[int, int] | None:
    """Free memory, and how much more Windows can promise to programs, in bytes."""
    if sys.platform != "win32":
        return None
    import ctypes

    class Status(ctypes.Structure):  # MEMORYSTATUSEX
        _fields_ = [("length", ctypes.c_uint32), ("load", ctypes.c_uint32)] + [
            (n, ctypes.c_uint64) for n in ("total", "free", "promised", "promisable", "virtual", "virtual_free", "extended")]

    status = Status(length=ctypes.sizeof(Status))
    if not ctypes.WinDLL("kernel32").GlobalMemoryStatusEx(ctypes.byref(status)):
        return None
    return status.free, status.promisable


def enough(needed: tuple[int, int]) -> bool:
    there = room()
    return there is not None and there[0] >= needed[0] and there[1] >= needed[1]


def _give_back(proc: subprocess.Popen) -> None:
    """Tell Windows that this program is idle and that others may have the memory it is using."""
    if sys.platform == "win32":
        import ctypes
        ctypes.WinDLL("psapi").EmptyWorkingSet(ctypes.c_void_p(int(proc._handle)))


class Waiting:
    """One Lean that loads `imports` and then waits for the file to read."""

    def __init__(self, key: tuple, command: list[str], **options):
        self.key = key
        self.loaded = threading.Event()  # it said so, or it ended
        self.taken = threading.Event()  # it has its file, or is not wanted any more
        self._claiming = threading.Lock()
        self.proc = stopping.start(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=subprocess.DEVNULL, **options)
        try:
            self._say(key[0])
        except OSError:
            pass  # it ended at once, which `alive` tells
        threading.Thread(target=self._listen, daemon=True).start()
        threading.Thread(target=self._look_after, daemon=True).start()

    def _say(self, *lines: str) -> None:
        self.proc.stdin.write("".join(line + "\n" for line in lines).encode("utf-8"))
        self.proc.stdin.flush()

    def _listen(self) -> None:
        for line in self.proc.stdout:
            if line.strip() == b"ready":
                if not self.taken.is_set():
                    _give_back(self.proc)
                self.loaded.set()
        self.loaded.set()

    def _look_after(self) -> None:
        end = time.monotonic() + UNUSED_SECONDS
        while not self.taken.wait(LOOK_SECONDS):
            if not self.alive():
                return
            if time.monotonic() > end or not enough(ROOM_TO_STAY):
                if self.claim():  # not if a file has come in this moment, as when the computer wakes
                    stopping.end_process(self.proc)
                return

    def alive(self) -> bool:
        return self.proc.poll() is None

    def claim(self) -> bool:
        """Whether it is the caller's from now on. Only one of those who ask is told so."""
        with self._claiming:
            if self.taken.is_set():
                return False
            self.taken.set()
            return True

    def end(self) -> None:
        self.taken.set()
        stopping.end_process(self.proc)

    def read(self, lean_file: Path, trace_path: Path, should_stop=None) -> bool:
        """Have it read the file, once it is claimed. False if it did not, for whatever reason."""
        with stopping.when_stopped(should_stop, lambda: stopping.end_process(self.proc)):
            try:
                self._say(str(lean_file), str(trace_path))
                self.proc.stdin.close()
            except OSError:
                pass
            code = self.proc.wait()
        if code != 0 and should_stop is not None and should_stop():
            raise stopping.Stopped()
        return code == 0


class Ahead:
    """The Lean that waits for this window's next file, if there is one."""

    def __init__(self):
        self._lock = threading.Lock()
        self._one: Waiting | None = None
        self._closed = False

    def start(self, key: tuple, command: list[str], **options) -> bool:
        """Have a Lean load key[0], unless one already has. The rest of the key is everything
        else the loading depends on."""
        with self._lock:
            if self._closed:
                return False
            if self._one is not None:
                if self._one.key == key and self._one.alive():
                    return True
                self._one.end()
                self._one = None
            if not enough(ROOM_TO_START):
                return False
            self._one = Waiting(key, command, **options)
            return True

    def take(self, key: tuple) -> Waiting | None:
        """The waiting Lean, if it loaded, or is loading, just this."""
        with self._lock:
            one, self._one = self._one, None
        if one is None:
            return None
        if one.key == key and one.alive() and one.claim():
            return one
        one.end()
        return None

    def let_go(self, for_good: bool = False) -> None:
        with self._lock:
            one, self._one = self._one, None
            self._closed = self._closed or for_good
        if one is not None:
            one.end()
