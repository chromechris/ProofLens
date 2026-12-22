"""ProofLens desktop app.

A small local web server does the work and a native window shows it:

  - the server (this file) runs Lean and the model in a background thread and
    exposes a handful of JSON endpoints;
  - the window (pywebview, i.e. the system's WebView2) displays app.html, which
    polls those endpoints and embeds the generated proof page.

Everything stays on this machine: the server listens on 127.0.0.1 only and
rejects requests that do not carry the token it hands to its own page.

Run from source:    python -m prooflens.app
Without a window:   python -m prooflens.app --no-window --port 8766   (then open the URL)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import mimetypes
import secrets
import subprocess
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse

from .backends import DEFAULT_OLLAMA_MODEL, BackendError, OllamaBackend
from .explain import (AUDIENCES, ExplainError, explain_document, explainable, missing_parts, parts_of,
                      valid_cached)
from .extract import (ExtractError, MathlibNeeded, app_data_dir, extract, extractor_is_built,
                      find_lake, mathlib_ready, resolve_env, setup_mathlib)
from . import firstrun
from .export import FORMATS, ExportError, default_name, export
from .model import build_document
from .render import render
from .stopping import Stopped

HERE = Path(__file__).resolve().parent
SHELL = HERE / "app.html"
VENDOR = HERE / "vendor"
MAX_RECENT = 8
# A file with more proofs than this is not explained whole unasked: the reader picks
# the proofs, or asks for all of them.
AUTO_LIMIT = 8
# Seconds the default local model takes for one part of a proof, for one reader, measured
# over 49 proofs. Only the first estimate uses it: after that a run goes by its own pace.
SECONDS_PER_PART = 25
READER_NAMES = {"mathematician": "Mathematician", "lean_learner": "Learning Lean",
                "undergraduate": "Undergraduate"}


class Settings:
    def __init__(self, path: Path):
        self.path = path
        # "reader": the reading in view, written first. "readers": "one" writes only that
        # reading, "all" goes on to the other two.
        self.data = {"model": DEFAULT_OLLAMA_MODEL, "recent": [], "reader": AUDIENCES[0], "readers": "one"}
        try:
            self.data.update(json.loads(path.read_text(encoding="utf-8")))
        except (OSError, ValueError):
            pass  # first run, or a damaged file: start from the defaults

    def save(self) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.path.write_text(json.dumps(self.data, indent=1), encoding="utf-8")

    def remember(self, file: str) -> None:
        recent = [file] + [r for r in self.data["recent"] if r != file]
        self.data["recent"] = recent[:MAX_RECENT]
        self.save()


class Controller:
    """Owns the one running job and everything the window needs to display.

    A job has two stages. Lean checks the file, which takes seconds and puts the Exact
    reading on screen. Then the model writes, one (proof, reader) pair at a time: the
    reading in view first, for the proofs asked for, in the order they were asked for.
    What to write next is worked out afresh after every pair, so a click in the window
    (another reader, another proof) takes effect at once."""

    def __init__(self, data_dir: Path | None = None):
        self.data_dir = data_dir or app_data_dir()
        self.settings = Settings(self.data_dir / "settings.json")
        if self.settings.data.get("reader") not in AUDIENCES:
            self.settings.data["reader"] = AUDIENCES[0]
        self.window = None  # set once the native window exists
        self.page: Path | None = None
        self.page_data = ""  # what the page shows, as JSON: an open page takes its updates from it
        self._lock = threading.RLock()
        self._render = threading.Lock()
        self._stop = threading.Event()
        self._checks: tuple[float, dict | None] = (0.0, None)
        self.doc = None  # the file Lean has checked
        self.out: Path | None = None  # where this file's page and readings are kept
        self.result = {"model": None, "theorems": {}, "failed": {}}  # the saved readings that still hold
        self.wanted: list[str] = []  # ids of the proofs to explain, in order
        self.again: set[tuple[str, str]] = set()  # (proof, reader) pairs to write anew
        self.gave_up: set[tuple[str, str]] = set()  # pairs the model could not write in this run
        self.now: tuple[str, str] | None = None  # the pair being written
        self._pace = [0, 0.0]  # parts written since the app started, and the seconds they took
        self._done = 0  # parts written since the queue was last empty
        # Something being put in place (Lean, Ollama, a model): {"what", "state", "message"}.
        self.setting_up = {"what": None, "state": "idle", "message": ""}
        self.exported: Path | None = None  # the last document written, which may be shown in its folder
        self.job = {"state": "idle", "file": None, "message": "", "done": 0, "total": 0, "left": None,
                    "version": 0, "generation": 0, "error": None, "summary": None, "proofs": None}

    # ---- environment ------------------------------------------------------

    def backend(self) -> OllamaBackend:
        # The model's "reasoning" mode is not offered in the app: with the default
        # model it took many minutes per proof and often ran out of room mid-answer.
        return OllamaBackend(self.settings.data["model"], think=False)

    def checks(self, fresh: bool = False) -> dict:
        """What the app depends on, and whether each piece is in place."""
        now = time.monotonic()
        if not fresh and self._checks[1] is not None and now - self._checks[0] < 4:
            return self._checks[1]
        try:
            find_lake()
            lean = True
        except ExtractError:
            lean = False
        backend = self.backend()
        try:
            installed = backend.installed_models(timeout=3)
            ollama = True
        except BackendError:
            installed, ollama = [], False
        result = {
            "lean": lean,
            "mathlib": mathlib_ready(),
            "ollama": ollama,
            "ollamaInstalled": ollama or firstrun.find_ollama() is not None,
            # Embedding models cannot write text, so they are not offered.
            "models": sorted(m for m in installed if "embed" not in m),
            "modelReady": backend.has_model(installed),
        }
        self._checks = (now, result)
        return result

    # ---- what is to be written --------------------------------------------

    def _readers(self) -> list[str]:
        """The readers to write for: the one in view first."""
        first = self.settings.data["reader"]
        if self.settings.data.get("readers") == "all":
            return [first] + [a for a in AUDIENCES if a != first]
        return [first]

    def _queue(self) -> list[tuple[str, str, int]]:
        """Every (proof, reader) pair still to write, in order, with its number of parts."""
        if self.doc is None:
            return []
        proofs = {t.id: t for t in explainable(self.doc)}
        queue = []
        for reader in self._readers():
            for tid in self.wanted:
                pair = (tid, reader)
                if tid not in proofs or pair in self.gave_up:
                    continue
                missing = len(missing_parts(self.result["theorems"].get(tid), proofs[tid], [reader]))
                if pair in self.again:
                    missing = len(parts_of(proofs[tid]))
                if missing:
                    queue.append((tid, reader, missing))
        return queue

    def _progress(self) -> None:
        """How far the queue has got, and roughly how long the rest will take."""
        with self._lock:
            queue = self._queue()
            left = sum(parts for _, _, parts in queue)
            parts, seconds = self._pace
            each = seconds / parts if parts else SECONDS_PER_PART
            changes = {"done": self._done, "total": self._done + left, "left": round(left * each)}
            if self.now is not None and self.doc is not None:
                name = self.doc.theorem(self.now[0]).name
                changes["message"] = f"Explaining {name} ({READER_NAMES[self.now[1]]} reading)"
            self.job.update(changes)

    def _proofs(self) -> dict | None:
        """For the toolbar: how many proofs there are, how many were asked for, and how long
        the reading in view would take for all of them."""
        if self.doc is None:
            return None
        todo = explainable(self.doc)
        reader = self.settings.data["reader"]
        parts = sum(len(missing_parts(self.result["theorems"].get(t.id), t, [reader])) for t in todo)
        done, seconds = self._pace
        return {"all": len(todo), "wanted": len([t for t in todo if t.id in self.wanted]),
                "allSeconds": round(parts * (seconds / done if done else SECONDS_PER_PART))}

    # ---- the job ----------------------------------------------------------

    def _set(self, **changes) -> None:
        with self._lock:
            self.job.update(changes)

    def start(self, path: str, force: bool = False, reader: str | None = None) -> None:
        file = Path(path.strip().strip('"'))
        if file.suffix.lower() != ".lean":
            raise ValueError("Choose a file ending in .lean.")
        if not file.is_file():
            raise ValueError(f"File not found: {file}")
        with self._lock:
            if self.job["state"] == "running":
                raise ValueError("Still working on the current file. Stop it first.")
            self._stop.clear()
            if reader in AUDIENCES:
                self.settings.data["reader"] = reader
            self.doc, self.wanted, self.again, self.gave_up, self.now, self._done = None, [], set(), set(), None, 0
            self.job.update(state="running", file=str(file), done=0, total=0, left=None, error=None,
                            summary=None, proofs=None, generation=self.job["generation"] + 1,
                            message="Checking the proofs with Lean…")
        threading.Thread(target=self._run, args=(file, force), daemon=True).start()

    def paste(self, text: str, reader: str | None = None) -> None:
        """Open Lean code that was pasted in: it is kept as a file of its own, named after
        its contents, so the same code is recognised the next time."""
        text = text.replace("\r\n", "\n").strip("\n")
        if not text.strip():
            raise ValueError("Paste some Lean code first.")
        folder = self.data_dir / "pasted"
        folder.mkdir(parents=True, exist_ok=True)
        file = folder / f"Pasted-{hashlib.sha1(text.encode('utf-8')).hexdigest()[:8]}.lean"
        file.write_text(text + "\n", encoding="utf-8")
        self.start(str(file), reader=reader)

    def stop(self) -> None:
        self._stop.set()
        if self.job["state"] == "running":
            self._set(message="Stopping…")

    def explain(self, ids: list[str] | str, again: bool = False, reader: str | None = None) -> None:
        """Ask for proofs to be explained: some (they go to the front of the queue), "all",
        or none, which only takes up again what was stopped. `again` writes the readings
        in view anew."""
        with self._lock:
            if self.doc is None:
                raise ValueError("Lean is still checking the file." if self.job["state"] == "running"
                                 else "Open a Lean file first.")
            known = [t.id for t in explainable(self.doc)]
            if reader in AUDIENCES and reader != self.settings.data["reader"]:
                self.settings.data["reader"] = reader
                self.settings.save()
            if ids == "all":
                ids = known
                self.wanted = list(known)
            else:
                ids = [i for i in ids if i in known]
                self.wanted = ids + [i for i in self.wanted if i not in ids]
            if again:
                self.again |= {(i, r) for i in ids for r in self._readers()}
            self.gave_up -= {(i, r) for i in ids or known for r in AUDIENCES}
            started = self._kick()
        if not started:
            self._show()  # the page says what is waiting its turn

    def set_reader(self, reader: str) -> None:
        """The reading the window now shows. It is written next; and if nothing is being
        written, it is begun now for the proofs asked for (not after a Stop)."""
        with self._lock:
            if reader not in AUDIENCES or reader == self.settings.data["reader"]:
                return
            self.settings.data["reader"] = reader
            self.settings.save()
            if self.doc is None:
                return
            started = self.job["state"] == "done" and bool(self._queue()) and self._kick()
        if not started:
            self._show()

    def _kick(self) -> bool:
        """Start writing unless a job is running already. Call with the lock held."""
        if self.job["state"] == "running":
            return False
        self._stop.clear()
        self._done = 0
        self.job.update(state="running", error=None, summary=None, message="Writing the explanations…")
        threading.Thread(target=self._work, daemon=True).start()
        return True

    def _show(self) -> None:
        """Put the page on screen as things now stand."""
        with self._render:
            doc, out = self.doc, self.out
            if doc is None or out is None:
                return
            result = valid_cached(doc, out / "explanations.json")
            with self._lock:
                self.result = result
                running = self.job["state"] == "running"
                waiting: dict[str, list[str]] = {}
                for tid, reader, _ in self._queue() if running else []:
                    waiting.setdefault(tid, []).append(reader)
                state = {"waiting": waiting, "now": list(self.now) if self.now and running else None}
            self.page_data = render(doc, result, out / "page.html", pending=running,
                                    katex_base="/vendor/katex", app=state)
            self.page = out / "page.html"
            with self._lock:
                self.job.update(version=self.job["version"] + 1, proofs=self._proofs())

    def _run(self, file: Path, force: bool) -> None:
        key = hashlib.sha1(str(file.resolve()).lower().encode("utf-8")).hexdigest()[:10]
        out = self.data_dir / "cache" / f"{file.stem}-{key}"
        try:
            self.settings.remember(str(file))
            self.page = None
            env = resolve_env(file)  # raises MathlibNeeded if Mathlib must be downloaded first
            if not extractor_is_built(env.toolchain):
                self._set(message="Preparing Lean for first use. This can take a minute…")
            elif env.kind != "core":
                self._set(message=f"Checking the proofs with Lean ({env.describe()}). "
                                  "Loading the library can take a minute after the computer starts, "
                                  "less from then on")
            trace = extract(file, out / "trace.json", env, self._stop.is_set, reuse=not force)
            doc = build_document(trace, file.read_text(encoding="utf-8"))
            todo = explainable(doc)
            saved = valid_cached(doc, out / "explanations.json")
            with self._lock:
                self.doc, self.out, self.result = doc, out, saved
                # A short file is explained whole. In a long one, only what was asked for before.
                self.wanted = [t.id for t in todo if len(todo) <= AUTO_LIMIT or t.id in saved["theorems"]]
                if force:
                    self.again = {(tid, reader) for tid in self.wanted for reader in self._readers()}
                self._set(message="Writing the explanations…")
        except Stopped:
            # Lean had not finished, so there is nothing to show: back to the opening screen.
            self._set(state="idle", file=None, message="")
            return
        except MathlibNeeded as e:
            # Not an error: the window offers the download and reopens the file after it.
            self._set(state="needs_mathlib", message="", error=str(e))
            return
        except (ExtractError, OSError, ValueError) as e:
            self._set(state="error", message="", error=str(e))
            return
        except Exception as e:  # a bug: report it in the window instead of dying silently
            self._set(state="error", message="", error=f"Unexpected error: {e!r}")
            return
        self._work()

    def _work(self) -> None:
        """Write what is in the queue, one (proof, reader) pair at a time, until it is empty."""
        doc, out = self.doc, self.out

        def report(event: dict) -> None:
            if event["type"] == "part":
                with self._lock:
                    self._done += 1
                    self._pace[0] += 1
                    self._pace[1] += event["seconds"]
                self._show()  # each part is on screen as soon as it is written
                self._progress()

        def finish(state: str, error: str | None = None) -> None:
            with self._lock:
                self.now = None
                final = self.result
                self.job.update(state=state, message="", left=None, error=error, summary={
                    "proofs": len(doc.theorems),
                    "explained": sum(1 for t in final["theorems"].values() if t.get("subproofs")),
                    "flagged": sum(len(t.get("findings", [])) for t in final["theorems"].values()),
                    "skipped": len(doc.theorems) - len(explainable(doc))})

        try:
            backend = None
            while True:
                with self._lock:
                    queue = self._queue()
                    if not queue:
                        finish("done")
                        break
                    tid, reader, _ = queue[0]
                    self.now = (tid, reader)
                    force = self.now in self.again
                    self.again.discard(self.now)
                self._show()  # Lean's own steps are on screen within seconds, and what is being written
                self._progress()
                backend = backend or self.backend()
                explain_document(doc, out / "explanations.json", backend, force=force, only=[tid],
                                 audiences=[reader], report=report, should_stop=self._stop.is_set)
                self._show()
                if missing_parts(self.result["theorems"].get(tid), doc.theorem(tid), [reader]):
                    self.gave_up.add((tid, reader))  # not tried again until it is asked for
        except Stopped:
            finish("stopped")
        except (ExplainError, BackendError, OSError, ValueError) as e:
            finish("error", str(e))  # what Lean produced stays; the error is shown above it
        except Exception as e:  # a bug: report it in the window instead of dying silently
            finish("error", f"Unexpected error: {e!r}")
        self._show()

    def download_mathlib(self) -> None:
        """Download Mathlib in the background, then reopen the file that needed it."""
        with self._lock:
            if self.job["state"] == "running":
                raise ValueError("Still working. Stop the current job first.")
            file = self.job["file"]
            self._stop.clear()
            self.job.update(state="running", done=0, total=0, left=None, error=None, summary=None,
                            message="Starting the Mathlib download…")

        def work() -> None:
            try:
                setup_mathlib(lambda line: self._set(message="Mathlib: " + line[:200]), self._stop.is_set)
            except Stopped:  # what was downloaded is kept, and is gone on from the next time
                self._set(state="idle", file=None, message="")
                return
            except (ExtractError, OSError) as e:
                self._set(state="error", message="", error=str(e))
                return
            self._checks = (0.0, None)
            if file:
                self._set(message="Checking the proofs with Lean…",
                          generation=self.job["generation"] + 1)
                self._run(Path(file), force=False)
            else:
                self._set(state="idle", message="")

        threading.Thread(target=work, daemon=True).start()

    # ---- putting in place what is missing ----------------------------------

    def set_up(self, what: str) -> None:
        """Install Lean, start Ollama or download the chosen model, in the background."""
        if what == "ollama-page":
            return firstrun.open_ollama_page()
        if what not in ("lean", "ollama", "model"):
            raise ValueError("Unknown thing to set up.")
        with self._lock:
            if self.setting_up["state"] == "running":
                raise ValueError("Still setting something up. Wait for it to finish.")
            self._stop_setup = threading.Event()
            self.setting_up = {"what": what, "state": "running", "message": "Starting…"}
        model = self.settings.data["model"]

        def report(line: str) -> None:
            with self._lock:
                self.setting_up["message"] = line

        def work() -> None:
            try:
                if what == "lean":
                    firstrun.install_lean(report)
                elif what == "ollama":
                    firstrun.start_ollama(report)
                else:
                    firstrun.download_model(model, report, self._stop_setup.is_set)
                state, message = "done", self.setting_up["message"]
            except firstrun.SetupError as e:
                state, message = "error", str(e)
            except Exception as e:  # a bug: say so in the window
                state, message = "error", f"Unexpected error: {e!r}"
            self._checks = (0.0, None)
            with self._lock:
                self.setting_up = {"what": what, "state": state, "message": message}

        threading.Thread(target=work, daemon=True).start()

    def stop_setup(self) -> None:
        getattr(self, "_stop_setup", threading.Event()).set()

    # ---- a reading as a document --------------------------------------------

    def export(self, reader: str, kind: str, target: str | None = None) -> str | None:
        """Write the reading `reader` of the open file as a document of format `kind`. With a
        window the place is asked for; None if the dialog was cancelled."""
        with self._lock:
            doc, result = self.doc, self.result
        if doc is None:
            raise ValueError("Open a file first.")
        if kind not in FORMATS:
            raise ValueError("Choose a format: " + ", ".join(FORMATS.values()) + ".")
        name = default_name(doc, reader)
        if target:
            where = Path(target)
        elif self.window is not None:
            import webview

            dialog = getattr(webview, "FileDialog", None)
            chosen = self.window.create_file_dialog(
                dialog.SAVE if dialog is not None else webview.SAVE_DIALOG,
                directory=self._folder(self.exported or self.job["file"]), save_filename=f"{name}.{kind}",
                file_types=(f"{FORMATS[kind]} (*.{kind})", "All files (*.*)"))
            if not chosen:
                return None
            where = Path(chosen if isinstance(chosen, str) else chosen[0])
        else:
            where = self.data_dir / "exports" / name
        try:
            written = export(doc, result, reader, kind, where, katex_dir=VENDOR / "katex")
        except (ExportError, OSError) as e:
            raise ValueError(str(e)) from e
        self.exported = written
        return str(written)

    def reveal(self) -> None:
        """Show the last exported document in its folder."""
        if self.exported is not None and self.exported.is_file() and sys.platform == "win32":
            subprocess.Popen(["explorer", "/select,", str(self.exported)])

    # ---- what the window asks for -----------------------------------------

    def _folder(self, file: str | Path | None) -> str:
        """The folder a file dialog should start in, given a file last used; "" (Windows
        chooses) if it is gone, or is the app's own folder of pasted code."""
        folder = Path(file).parent if file else None
        if folder is None or not folder.is_dir() or folder == self.data_dir / "pasted":
            return ""
        return str(folder)

    def pick_file(self) -> str | None:
        if self.window is None:
            raise ValueError("No file dialog is available here. Paste the file's path instead.")
        import webview

        dialog = getattr(webview, "FileDialog", None)
        kind = dialog.OPEN if dialog is not None else webview.OPEN_DIALOG
        recent = self.settings.data["recent"]
        chosen = self.window.create_file_dialog(
            kind, directory=next(filter(None, map(self._folder, recent)), ""), allow_multiple=False, file_types=("Lean files (*.lean)", "All files (*.*)"))
        return str(chosen[0]) if chosen else None

    def update_settings(self, changes: dict) -> None:
        if isinstance(changes.get("model"), str) and changes["model"].strip():
            self.settings.data["model"] = changes["model"].strip()
        started = True
        with self._lock:
            if changes.get("readers") in ("one", "all"):
                self.settings.data["readers"] = changes["readers"]
                # Asked for all three: the other two are begun, unless writing was stopped.
                started = self.doc is None or (
                    self.job["state"] == "done" and bool(self._queue()) and self._kick())
            self.settings.save()
        self._checks = (0.0, None)
        if not started:
            self._show()

    def status(self) -> dict:
        with self._lock:
            job = dict(self.job)
        # Shown until the work has really ended, whatever message the work itself sets meanwhile.
        job["stopping"] = job["state"] == "running" and self._stop.is_set()
        return {
            "job": job,
            "hasPage": self.page is not None and self.page.exists(),
            "checks": self.checks(),
            "setup": dict(self.setting_up),
            "settings": {"model": self.settings.data["model"], "reader": self.settings.data["reader"],
                         "readers": self.settings.data.get("readers", "one")},
            "recent": [r for r in self.settings.data["recent"] if Path(r).is_file()],
            "hasDialog": self.window is not None,
        }


def make_server(controller: Controller, port: int = 0) -> ThreadingHTTPServer:
    token = secrets.token_urlsafe(24)

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args) -> None:  # the packaged app has no console
            pass

        def _send(self, code: int, body: bytes, content_type: str) -> None:
            self.send_response(code)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(body)

        def _json(self, payload: dict, code: int = 200) -> None:
            self._send(code, json.dumps(payload).encode("utf-8"), "application/json")

        def _local(self) -> bool:
            # Refuse requests aimed at this port under another host name.
            return self.headers.get("Host", "").split(":")[0] in ("127.0.0.1", "localhost")

        def _authorised(self) -> bool:
            # Only our own page knows the token, and another site cannot send this header.
            return secrets.compare_digest(self.headers.get("X-ProofLens", ""), token)

        def do_GET(self) -> None:
            if not self._local():
                return self._json({"error": "forbidden"}, 403)
            path = urlparse(self.path).path
            if path == "/":
                html = SHELL.read_text(encoding="utf-8").replace("__TOKEN__", token)
                return self._send(200, html.encode("utf-8"), "text/html; charset=utf-8")
            if path == "/page":
                if controller.page is None or not controller.page.exists():
                    return self._json({"error": "no page yet"}, 404)
                return self._send(200, controller.page.read_bytes(), "text/html; charset=utf-8")
            if path == "/page-data":  # what an open page takes its updates from
                if not controller.page_data:
                    return self._json({"error": "no page yet"}, 404)
                return self._send(200, controller.page_data.encode("utf-8"), "application/json")
            if path.startswith("/vendor/"):
                target = (VENDOR / path[len("/vendor/"):]).resolve()
                if VENDOR.resolve() not in target.parents or not target.is_file():
                    return self._json({"error": "not found"}, 404)
                kind = mimetypes.guess_type(target.name)[0] or "application/octet-stream"
                return self._send(200, target.read_bytes(), kind)
            if path == "/api/status":
                if not self._authorised():
                    return self._json({"error": "forbidden"}, 403)
                return self._json(controller.status())
            self._json({"error": "not found"}, 404)

        def do_POST(self) -> None:
            try:
                # Read the body even of a request about to be refused: closing a
                # connection with unread data makes Windows reset it, and the caller
                # then sees a dropped connection instead of the refusal.
                length = min(int(self.headers.get("Content-Length") or 0), 1 << 20)
                raw = self.rfile.read(length)
                if not self._local() or not self._authorised():
                    return self._json({"error": "forbidden"}, 403)
                body = json.loads(raw or b"{}")
                path = urlparse(self.path).path
                if path == "/api/open":
                    controller.start(str(body.get("path", "")), force=bool(body.get("force")),
                                     reader=body.get("reader"))
                elif path == "/api/paste":
                    controller.paste(str(body.get("text", "")), reader=body.get("reader"))
                elif path == "/api/explain":
                    ids = body.get("ids")
                    if ids != "all" and not (isinstance(ids, list) and all(isinstance(i, str) for i in ids)):
                        raise ValueError("Say which proofs to explain.")
                    controller.explain(ids, again=bool(body.get("again")), reader=body.get("reader"))
                elif path == "/api/reader":
                    controller.set_reader(str(body.get("reader", "")))
                elif path == "/api/pick":
                    return self._json({"path": controller.pick_file()})
                elif path == "/api/export":
                    target = body.get("target")
                    return self._json({"path": controller.export(
                        str(body.get("reader", "")), str(body.get("format", "")),
                        target if isinstance(target, str) and target else None)})
                elif path == "/api/reveal":
                    controller.reveal()
                elif path == "/api/setup":
                    controller.set_up(str(body.get("what", "")))
                elif path == "/api/stop-setup":
                    controller.stop_setup()
                elif path == "/api/stop":
                    controller.stop()
                elif path == "/api/download-mathlib":
                    controller.download_mathlib()
                elif path == "/api/settings":
                    controller.update_settings(body)
                else:
                    return self._json({"error": "not found"}, 404)
                self._json({"ok": True})
            except ValueError as e:  # includes malformed JSON
                self._json({"error": str(e)}, 400)

    return ThreadingHTTPServer(("127.0.0.1", port), Handler)


WINDOW = (1440, 920)


def window_size() -> tuple[int, int]:
    """The size the window opens at, no larger than the screen has room for. A laptop's
    1920 x 1080 at 150 % scaling is 1280 x 720 to a program, less than `WINDOW`."""
    if sys.platform != "win32":
        return WINDOW
    import ctypes
    from ctypes import wintypes

    area, user32 = wintypes.RECT(), ctypes.windll.user32
    try:
        user32.SetProcessDPIAware()  # as the window library does: sizes in real pixels from here on
        scale = user32.GetDpiForSystem() / 96
        if not user32.SystemParametersInfoW(0x30, 0, ctypes.byref(area), 0):  # SPI_GETWORKAREA
            return WINDOW
    except (AttributeError, OSError):  # Windows before 10
        return WINDOW
    return (min(WINDOW[0], int((area.right - area.left) / scale)),
            min(WINDOW[1], int((area.bottom - area.top) / scale)))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="ProofLens", description="Explain Lean 4 proofs.")
    parser.add_argument("file", nargs="?", help="a .lean file to open straight away")
    parser.add_argument("--no-window", action="store_true",
                        help="only run the local server and print its address")
    parser.add_argument("--port", type=int, default=0, help="port for the local server")
    args = parser.parse_args(argv)

    controller = Controller()
    server = make_server(controller, args.port)
    url = f"http://127.0.0.1:{server.server_address[1]}/"
    threading.Thread(target=server.serve_forever, daemon=True).start()
    if args.file:
        try:
            controller.start(args.file)
        except ValueError as e:
            controller._set(state="error", error=str(e))

    if args.no_window:
        print(url, flush=True)
        try:
            while True:
                time.sleep(3600)
        except KeyboardInterrupt:
            return 0

    import webview

    width, height = window_size()
    controller.window = webview.create_window(
        "ProofLens", url, width=width, height=height, min_size=(min(960, width), min(600, height)))
    webview.start()
    return 0


if __name__ == "__main__":
    sys.exit(main())
