"""What the desktop app can put in place itself, so that nobody has to open a terminal:
Lean (with its official installer), the Ollama server (started if it is installed), and a
model (downloaded through Ollama). Each takes a `report` callback for one line of progress."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
import webbrowser
from pathlib import Path

from . import stopping
from .backends import _ollama_host

ELAN_SCRIPT = "https://elan.lean-lang.org/elan-init.ps1"  # Lean's own installer for Windows
OLLAMA_PAGE = "https://ollama.com/download"
_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)


class SetupError(Exception):
    pass


def lean_bin() -> Path:
    return Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan") / "bin"


def install_lean(report=lambda line: None, modify_path: bool = True) -> None:
    """Install elan, Lean's version manager, without asking questions. No Lean version is
    downloaded here: the first file opened fetches the one ProofLens was built for."""
    if os.name != "nt":
        raise SetupError("On this system, install Lean from https://lean-lang.org/install/ and restart ProofLens.")
    report("Downloading Lean's installer…")
    with tempfile.TemporaryDirectory(prefix="prooflens-lean-") as folder:
        script = Path(folder) / "elan-init.ps1"
        try:
            with urllib.request.urlopen(ELAN_SCRIPT, timeout=60) as reply:
                script.write_bytes(reply.read())
        except (urllib.error.URLError, OSError) as e:
            raise SetupError(f"Could not download Lean's installer ({e}). Check the internet connection.") from e
        options = "-NoPrompt 1 -DefaultToolchain none" + ("" if modify_path else " -NoModifyPath 1")
        report("Installing Lean…")
        try:
            done = subprocess.run(
                ["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", f"& '{script}' {options}"],
                capture_output=True, text=True, timeout=900, creationflags=_NO_WINDOW)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise SetupError(f"Lean's installer did not finish ({e}).") from e
    if not (lean_bin() / "lake.exe").exists():
        tail = (done.stdout + done.stderr).strip().splitlines()[-3:]
        raise SetupError("Lean's installer finished but Lean is not there. " + " ".join(tail))
    report("Lean is installed.")


def find_ollama() -> str | None:
    """The Ollama program, if it is installed."""
    found = shutil.which("ollama")
    if found:
        return found
    local = os.environ.get("LOCALAPPDATA")
    if local and (Path(local) / "Programs" / "Ollama" / "ollama.exe").is_file():
        return str(Path(local) / "Programs" / "Ollama" / "ollama.exe")
    return None


def ollama_running(timeout: float = 3) -> bool:
    try:
        with urllib.request.urlopen(_ollama_host() + "/api/tags", timeout=timeout):
            return True
    except (urllib.error.URLError, OSError):
        return False


def start_ollama(report=lambda line: None, shared: str | None = None) -> None:
    """Start the Ollama server and wait until it answers. It ends with ProofLens: with the last
    of the windows that have joined the job named `shared`."""
    program = find_ollama()
    if program is None:
        raise SetupError("Ollama is not installed. Get it from ollama.com, install it, then come back.")
    report("Starting Ollama…")
    try:
        stopping.start([program, "serve"], shared, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                       stdin=subprocess.DEVNULL, creationflags=_NO_WINDOW, cwd=Path(program).parent)
    except OSError as e:
        raise SetupError(f"Could not start Ollama ({e}).") from e
    for _ in range(40):
        if ollama_running(1):
            report("Ollama is running. It closes with ProofLens.")
            return
        time.sleep(0.5)
    raise SetupError("Ollama was started but does not answer. Start the Ollama app from the Start menu.")


def open_ollama_page() -> None:
    webbrowser.open(OLLAMA_PAGE)


def _size(count: float) -> str:
    return f"{count / 1e9:.1f} GB" if count >= 1e9 else f"{count / 1e6:.0f} MB"


def download_model(model: str, report=lambda line: None, should_stop=lambda: False) -> None:
    """Have Ollama download `model`, reporting how far it has got."""
    request = urllib.request.Request(
        _ollama_host() + "/api/pull", data=json.dumps({"model": model, "stream": True}).encode("utf-8"),
        headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(request, timeout=120) as reply:
            for raw in reply:
                if should_stop():
                    raise SetupError("The download was stopped. What was fetched is kept and it goes on from there next time.")
                try:
                    event = json.loads(raw)
                except ValueError:
                    continue
                if event.get("error"):
                    raise SetupError(f"Ollama could not download {model}: {event['error']}")
                total, completed = event.get("total"), event.get("completed")
                if total and completed is not None:
                    report(f"Downloading {model}: {_size(completed)} of {_size(total)} ({100 * completed // total}%)")
                elif event.get("status"):
                    report(f"Downloading {model}: {event['status']}")
    except urllib.error.HTTPError as e:
        detail = e.read().decode("utf-8", errors="replace")[:300]
        raise SetupError(f"Ollama could not download {model}: {detail}") from e
    except (urllib.error.URLError, OSError) as e:
        raise SetupError(f"Could not reach Ollama to download {model} ({e}).") from e
    report(f"{model} is downloaded.")
