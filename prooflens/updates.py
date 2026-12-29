"""Newer versions of ProofLens: looked for on GitHub when the app opens, and installed only when
the user asks for it.

Looking sends one request, for the latest release of the project's public repository; it carries
nothing about the user, the computer or the files. An update is the release's setup program. It is
run only if it came over a secure connection from this repository's releases and is, to the byte,
the file whose SHA-256 GitHub gives for it. The setup program then waits until ProofLens is closed,
replaces it, and starts the new one: see `update` in packaging/setup_app.py."""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request
import webbrowser
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import urlparse

from . import __version__, stopping
from .stopping import Stopped

REPOSITORY = "chromechris/ProofLens"
LATEST = f"https://api.github.com/repos/{REPOSITORY}/releases/latest"  # drafts and trial releases are not in it
PAGES = f"https://github.com/{REPOSITORY}/releases"
SETUP = "ProofLens-Setup.exe"
MOST = 500_000_000  # bytes: a setup program larger than this is not one of ours
HEADERS = {"User-Agent": "ProofLens", "Accept": "application/vnd.github+json"}
UNINSTALL_KEY = r"Software\Microsoft\Windows\CurrentVersion\Uninstall\ProofLens"  # as in setup_app.py


class UpdateError(Exception):
    """What went wrong, said to the user."""


@dataclass(frozen=True)
class Release:
    version: str
    page: str
    url: str = ""  # of its setup program; empty: there is none that could be trusted
    size: int = 0
    sha256: str = ""


def number(version: str) -> tuple[int, ...] | None:
    """A version such as 1.6.0 or v1.6 for comparing, or None if it is not one."""
    found = re.fullmatch(r"v?(\d{1,6}(?:\.\d{1,6}){1,3})", version.strip())
    if not found:
        return None
    parts = [int(n) for n in found.group(1).split(".")]
    while parts and parts[-1] == 0:
        parts.pop()  # 1.6 and 1.6.0 are the same
    return tuple(parts)


def newer(version: str, than: str = __version__) -> bool:
    there, here = number(version), number(than)
    return there is not None and here is not None and there > here


def _open(url: str, timeout: float):
    """Ask over a secure connection, and take the answer only from one."""
    reply = urllib.request.urlopen(urllib.request.Request(url, headers=HEADERS), timeout=timeout)
    if urlparse(reply.geturl()).scheme != "https":
        reply.close()
        raise UpdateError("The answer did not come over a secure connection.")
    return reply


def read_release(data) -> Release | None:
    """What GitHub says about a release. What is not as it should be is not made use of."""
    if not isinstance(data, dict) or data.get("draft") or data.get("prerelease"):
        return None
    tag = data.get("tag_name")
    if not isinstance(tag, str) or number(tag) is None:
        return None
    version, page = tag.strip().lstrip("v"), data.get("html_url")
    if not isinstance(page, str) or not page.startswith(PAGES + "/"):
        page = PAGES
    for asset in data.get("assets") if isinstance(data.get("assets"), list) else []:
        if not isinstance(asset, dict) or asset.get("name") != SETUP:
            continue
        url, size, digest = asset.get("browser_download_url"), asset.get("size"), asset.get("digest")
        digest = re.fullmatch(r"sha256:([0-9a-f]{64})", digest) if isinstance(digest, str) else None
        if (url == f"{PAGES}/download/{tag}/{SETUP}" and type(size) is int and 0 < size <= MOST and digest
                and asset.get("state", "uploaded") == "uploaded"):
            return Release(version, page, url, size, digest.group(1))
    return Release(version, page)


def latest(timeout: float = 15) -> Release | None:
    """The latest release, or None if there is none."""
    try:
        with _open(LATEST, timeout) as reply:
            data = json.loads(reply.read(4_000_000))
    except urllib.error.HTTPError as e:
        e.close()
        if e.code == 404:
            return None
        if e.code in (403, 429):
            raise UpdateError("GitHub answers no more questions from this internet address for now. Try again in an hour.") from e
        raise UpdateError(f"GitHub could not say whether there is a newer version (error {e.code}). Try again later.") from e
    except (OSError, ValueError) as e:  # URLError is an OSError
        raise UpdateError(f"GitHub could not be asked for a newer version ({getattr(e, 'reason', e)}). "
                          "Check the internet connection.") from e
    return read_release(data)


def download(release: Release, folder: Path, report=lambda done, size: None, should_stop=lambda: False) -> Path:
    """Fetch the setup program into `folder`. It gets its name, and can be run, only once it has
    turned out to be the file the release has."""
    if not release.url:
        raise UpdateError("This release has no setup program that ProofLens can check.")
    part, done, sum_ = folder / (SETUP + ".unfinished"), 0, hashlib.sha256()
    try:
        with _open(release.url, 60) as reply, open(part, "wb") as f:
            while chunk := reply.read(1 << 18):
                if should_stop():
                    raise Stopped()
                done += len(chunk)
                if done > release.size:
                    break
                sum_.update(chunk)
                f.write(chunk)
                report(done, release.size)
            f.flush()
            os.fsync(f.fileno())
    except OSError as e:
        raise UpdateError(f"The download broke off ({getattr(e, 'reason', e)}). Nothing was changed.") from e
    if done != release.size or sum_.hexdigest() != release.sha256:
        part.unlink(missing_ok=True)
        raise UpdateError("What arrived is not the file GitHub has for this release, so it was thrown away. "
                          "Nothing was changed. Try again.")
    os.replace(part, folder / SETUP)
    return folder / SETUP


def program_folder() -> Path | None:
    """The folder of the packaged app that is running. None when it is run from source, which is
    updated with git."""
    if sys.platform != "win32" or not getattr(sys, "frozen", False):
        return None
    return Path(sys.executable).resolve().parent


def is_registered(folder: Path) -> bool:
    """Whether the copy in this folder is the one under Installed apps. Another one (the unpacked
    zip, a copy for trying out) is updated without touching shortcuts or that entry."""
    import winreg
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, UNINSTALL_KEY) as key:
            there = Path(str(winreg.QueryValueEx(key, "InstallLocation")[0]))
        return os.path.normcase(there.resolve()) == os.path.normcase(folder.resolve())
    except (OSError, ValueError):
        return False


def command(setup: Path, folder: Path) -> list[str]:
    return [str(setup), "--update", "--dir", str(folder)] + ([] if is_registered(folder) else ["--no-register"])


def begin(setup: Path, folder: Path) -> None:
    """Start the setup program, which goes on when this one has ended. It is in nobody's way: not
    in the app's folder, and not among the programs that end with the app."""
    with stopping.launching():
        subprocess.Popen(command(setup, folder), cwd=str(setup.parent), stdin=subprocess.DEVNULL,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                         env={**os.environ, "PYINSTALLER_RESET_ENVIRONMENT": "1"})


class Updater:
    """What the window shows about updates. `state`: "idle" (nothing known), "checking", "none",
    "available", "downloading", "starting" (the app is about to close) or "error"."""

    def __init__(self, folder: Path, leave=lambda: None):
        self.folder, self.leave = folder, leave  # `leave` closes the app
        self.release: Release | None = None
        self._lock, self._stop = threading.Lock(), threading.Event()
        self._state = {"state": "idle", "message": "", "done": 0}

    def _set(self, **changes) -> None:
        with self._lock:
            self._state.update(changes)

    def status(self) -> dict:
        with self._lock:
            state, release = dict(self._state), self.release
        return {**state, "version": release.version if release else "", "size": release.size if release else 0,
                "installs": bool(release and release.url and program_folder())}

    def _begin(self, state: str, unless: tuple[str, ...]) -> bool:
        with self._lock:
            if self._state["state"] in unless:
                return False
            self._state = {"state": state, "message": "", "done": 0}
            return True

    def check(self, asked: bool = True) -> threading.Thread | None:
        """Look for a newer version, in the background. Unless the user asked for it, failing is
        not worth a word: the app is made to work offline."""
        if not self._begin("checking", ("checking", "downloading", "starting")):
            return None

        def work() -> None:
            try:
                release = latest()
            except UpdateError as e:
                return self._set(state="error" if asked else "idle", message=str(e) if asked else "")
            except Exception as e:  # a bug must not keep the button grey
                return self._set(state="error" if asked else "idle", message=f"Unexpected error: {e!r}" if asked else "")
            there = release is not None and newer(release.version)
            with self._lock:
                self.release = release if there else None
            self._set(state="available" if there else "none")

        thread = threading.Thread(target=work, daemon=True)
        thread.start()
        return thread

    def at_start(self, look: bool) -> threading.Thread:
        """What is done as the app opens: the setup program that has just put it there is thrown
        away, and a newer version looked for."""
        done_with = list(self.folder.iterdir()) if self.folder.is_dir() else []

        def work() -> None:
            for _ in range(10):  # that setup program ends about now: Windows keeps it as long as it runs
                for old in done_with:
                    shutil.rmtree(old, ignore_errors=True)
                if not any(old.exists() for old in done_with):
                    return
                time.sleep(2)

        thread = threading.Thread(target=work, daemon=True)
        if look:
            self.check(asked=False)
        thread.start()
        return thread

    def install(self) -> threading.Thread:
        """Fetch the newer version, hand over to its setup program and close the app."""
        release, program = self.release, program_folder()
        if release is None:
            raise ValueError("There is no newer version to install.")
        if program is None or not release.url:
            raise ValueError("This copy cannot replace itself. Get the new version from its page.")
        if not self._begin("downloading", ("checking", "downloading", "starting")):
            raise ValueError("Already at it.")
        self._stop.clear()

        def work() -> None:
            try:
                self.folder.mkdir(parents=True, exist_ok=True)
                place = Path(tempfile.mkdtemp(dir=self.folder))
                setup = download(release, place, lambda done, size: self._set(done=done), self._stop.is_set)
                if self._stop.is_set():
                    raise Stopped()
                self._set(state="starting")
                begin(setup, program)
            except Stopped:
                self._set(state="available", message="", done=0)
            except UpdateError as e:
                self._set(state="error", message=str(e))
            except OSError as e:
                self._set(state="error", message=f"The update could not be started ({e}). Nothing was changed.")
            except Exception as e:
                self._set(state="error", message=f"Unexpected error: {e!r}")
            else:
                self.leave()

        thread = threading.Thread(target=work, daemon=True)
        thread.start()
        return thread

    def stop(self) -> None:
        self._stop.set()

    def show(self) -> None:
        """The release's page, in the browser."""
        webbrowser.open(self.release.page if self.release else PAGES)
