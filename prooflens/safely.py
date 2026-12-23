"""Keeping what is saved whole. The computer can lose power, or the app be ended, at any moment,
and a second ProofLens window may be at work on the same files."""
from __future__ import annotations

import itertools
import json
import os
import shutil
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path

from .stopping import Stopped

_count = itertools.count()
LEFTOVER = ".unfinished"  # ends the name of a file that is still being written
OLD = 24 * 3600


def _held_for_a_moment(act, seconds: float = 3):
    """Do `act`, again for a while where Windows refuses it: a virus scanner or a reader may
    hold a file for an instant."""
    end = time.monotonic() + seconds
    while True:
        try:
            return act()
        except PermissionError:
            if time.monotonic() > end:
                raise
            time.sleep(0.05)


def write_bytes(path: Path, data: bytes, last: bool = True) -> None:
    """Write a file so that whatever happens it is either as it was or whole: under another name
    first, and put in place once it is on the disk. `last`: it has to outlive a loss of power;
    not needed for what can be made again at once."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    part = path.with_name(f"{path.name}.{os.getpid()}-{next(_count)}{LEFTOVER}")
    try:
        with open(part, "wb") as f:
            f.write(data)
            if last:
                f.flush()
                os.fsync(f.fileno())
        _held_for_a_moment(lambda: os.replace(part, path))
    except BaseException:
        part.unlink(missing_ok=True)
        raise


def read_bytes(path: Path) -> bytes:
    """Read a file that may be replaced at this very moment: Windows refuses that for an instant."""
    return _held_for_a_moment(Path(path).read_bytes)


def write_text(path: Path, text: str, last: bool = True) -> None:
    write_bytes(path, text.replace("\n", os.linesep).encode("utf-8"), last)


def clear_leftovers(folder: Path, older: float = OLD) -> None:
    """Remove files that were being written here when a ProofLens was ended."""
    for part in folder.glob("*" + LEFTOVER):
        try:
            if time.time() - part.stat().st_mtime > older:
                part.unlink()
        except OSError:
            pass


def clear_temporary(prefix: str = "prooflens-") -> None:
    """The same for ProofLens's own folders among Windows's temporary files."""
    for folder in Path(tempfile.gettempdir()).glob(prefix + "*"):
        try:
            if folder.is_dir() and time.time() - folder.stat().st_mtime > OLD:
                shutil.rmtree(folder, ignore_errors=True)
        except OSError:
            pass


def read_json(path: Path, right=lambda data: isinstance(data, dict)) -> tuple[dict | None, Path | None]:
    """What a file of ours holds: (its contents or None, the name it was put aside under or None).
    A file that cannot be read as what it should be is not thrown away: someone may still get
    something out of it. An OSError (the disk, no access) is the caller's: the file may be sound."""
    try:
        raw = read_bytes(path)
    except FileNotFoundError:
        return None, None
    try:
        data = json.loads(raw.decode("utf-8"))
        if right(data):
            return data, None
    except ValueError:
        pass
    aside = path.with_name(f"{path.stem} (damaged {time.strftime('%Y-%m-%d %H.%M.%S')}){path.suffix}")
    _held_for_a_moment(lambda: os.replace(path, aside))
    return None, aside


class Lock:
    """A file that one ProofLens at a time can hold. Windows lets go of it by itself when the
    program ends, however it ends, so a lock is never left behind."""

    def __init__(self, path: Path):
        self.path, self._file = Path(path), None

    def take(self) -> bool:
        """Whether this window has it now."""
        if self._file is not None:
            return True
        self.path.parent.mkdir(parents=True, exist_ok=True)
        f = open(self.path, "a+b")
        try:
            f.seek(0)
            if os.name == "nt":
                import msvcrt
                msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            f.close()
            return False
        self._file = f
        return True

    def release(self) -> None:
        if self._file is not None:
            f, self._file = self._file, None
            f.close()  # which lets go of it


@contextmanager
def alone(path: Path, should_stop=None):
    """Wait until no other ProofLens holds the lock at `path`, and hold it meanwhile."""
    lock = Lock(path)
    while not lock.take():
        if should_stop is not None and should_stop():
            raise Stopped()
        time.sleep(0.2)
    try:
        yield
    finally:
        lock.release()
