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
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse

from .backends import DEFAULT_OLLAMA_MODEL, BackendError, OllamaBackend
from .explain import Cancelled, ExplainError, explain_document, explainable, valid_cached
from .extract import (ExtractError, MathlibNeeded, app_data_dir, extract, extractor_is_built,
                      find_lake, mathlib_ready, resolve_env, setup_mathlib)
from .model import build_document
from .render import render

HERE = Path(__file__).resolve().parent
SHELL = HERE / "app.html"
VENDOR = HERE / "vendor"
MAX_RECENT = 8


class Settings:
    def __init__(self, path: Path):
        self.path = path
        self.data = {"model": DEFAULT_OLLAMA_MODEL, "recent": []}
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
    """Owns the one running job and everything the window needs to display."""

    def __init__(self, data_dir: Path | None = None):
        self.data_dir = data_dir or app_data_dir()
        self.settings = Settings(self.data_dir / "settings.json")
        self.window = None  # set once the native window exists
        self.page: Path | None = None
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._checks: tuple[float, dict | None] = (0.0, None)
        self.job = {"state": "idle", "file": None, "message": "", "done": 0, "total": 0,
                    "version": 0, "error": None, "summary": None}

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
            # Embedding models cannot write text, so they are not offered.
            "models": sorted(m for m in installed if "embed" not in m),
            "modelReady": backend.has_model(installed),
        }
        self._checks = (now, result)
        return result

    # ---- the job ----------------------------------------------------------

    def _set(self, **changes) -> None:
        with self._lock:
            self.job.update(changes)

    def start(self, path: str, force: bool = False) -> None:
        file = Path(path.strip().strip('"'))
        if file.suffix.lower() != ".lean":
            raise ValueError("Choose a file ending in .lean.")
        if not file.is_file():
            raise ValueError(f"File not found: {file}")
        with self._lock:
            if self.job["state"] == "running":
                raise ValueError("Still working on the current file. Stop it first.")
            self._stop.clear()
            self.job.update(state="running", file=str(file), done=0, total=0, error=None,
                            summary=None, message="Checking the proofs with Lean…")
        threading.Thread(target=self._run, args=(file, force), daemon=True).start()

    def stop(self) -> None:
        self._stop.set()
        if self.job["state"] == "running":
            self._set(message="Stopping after the current step…")

    def _run(self, file: Path, force: bool) -> None:
        key = hashlib.sha1(str(file.resolve()).lower().encode("utf-8")).hexdigest()[:10]
        out = self.data_dir / "cache" / f"{file.stem}-{key}"
        explanations_path, page = out / "explanations.json", out / "page.html"
        doc = None

        def show(pending: bool) -> None:
            render(doc, valid_cached(doc, explanations_path), page, pending=pending,
                   katex_base="/vendor/katex")
            self.page = page
            self._set(version=self.job["version"] + 1)

        try:
            self.settings.remember(str(file))
            self.page = None
            env = resolve_env(file)  # raises MathlibNeeded if Mathlib must be downloaded first
            if not extractor_is_built(env.toolchain):
                self._set(message="Preparing Lean for first use. This can take a minute…")
            elif env.kind != "core":
                self._set(message=f"Checking the proofs with Lean ({env.describe()}). "
                                  "Loading the library takes a few seconds…")
            trace = extract(file, out / "trace.json", env)
            doc = build_document(trace, file.read_text(encoding="utf-8"))
            todo = explainable(doc)
            self._set(total=len(todo))
            show(pending=bool(todo))  # Lean's own steps are on screen within seconds

            def report(event: dict) -> None:
                if event["type"] == "theorem_start":
                    self._set(message=f"Explaining {event['name']} "
                                      f"({event['index']} of {event['total']})…")
                elif event["type"] in ("theorem_done", "theorem_failed"):
                    self._set(done=event["index"])
                    show(pending=event["index"] < event["total"])

            if todo:
                self._set(message="Writing the explanations…")
                explain_document(doc, explanations_path, self.backend(), force=force,
                                 report=report, should_stop=self._stop.is_set)
            show(pending=False)
            final = valid_cached(doc, explanations_path)
            flagged = sum(len(t["findings"]) for t in final["theorems"].values())
            self._set(state="done", message="", summary={
                "proofs": len(doc.theorems), "explained": len(final["theorems"]),
                "flagged": flagged, "skipped": len(doc.theorems) - len(todo)})
        except MathlibNeeded as e:
            # Not an error: the window offers the download and reopens the file after it.
            self._set(state="needs_mathlib", message="", error=str(e))
        except Cancelled:
            show(pending=False)
            self._set(state="stopped", message="")
        except (ExtractError, ExplainError, BackendError, OSError, ValueError) as e:
            if doc is not None:
                show(pending=False)  # keep what Lean produced; the error is shown above it
            self._set(state="error", message="", error=str(e))
        except Exception as e:  # a bug: report it in the window instead of dying silently
            self._set(state="error", message="", error=f"Unexpected error: {e!r}")

    def download_mathlib(self) -> None:
        """Download Mathlib in the background, then reopen the file that needed it."""
        with self._lock:
            if self.job["state"] == "running":
                raise ValueError("Still working. Stop the current job first.")
            file = self.job["file"]
            self.job.update(state="running", done=0, total=0, error=None, summary=None,
                            message="Starting the Mathlib download…")

        def work() -> None:
            try:
                setup_mathlib(lambda line: self._set(message="Mathlib: " + line[:200]))
            except (ExtractError, OSError) as e:
                self._set(state="error", message="", error=str(e))
                return
            self._checks = (0.0, None)
            if file:
                self._set(message="Checking the proofs with Lean…")
                self._run(Path(file), force=False)
            else:
                self._set(state="idle", message="")

        threading.Thread(target=work, daemon=True).start()

    # ---- what the window asks for -----------------------------------------

    def pick_file(self) -> str | None:
        if self.window is None:
            raise ValueError("No file dialog is available here. Paste the file's path instead.")
        import webview

        dialog = getattr(webview, "FileDialog", None)
        kind = dialog.OPEN if dialog is not None else webview.OPEN_DIALOG
        chosen = self.window.create_file_dialog(
            kind, allow_multiple=False, file_types=("Lean files (*.lean)", "All files (*.*)"))
        return str(chosen[0]) if chosen else None

    def update_settings(self, changes: dict) -> None:
        if isinstance(changes.get("model"), str) and changes["model"].strip():
            self.settings.data["model"] = changes["model"].strip()
        self.settings.save()
        self._checks = (0.0, None)

    def status(self) -> dict:
        with self._lock:
            job = dict(self.job)
        return {
            "job": job,
            "hasPage": self.page is not None and self.page.exists(),
            "checks": self.checks(),
            "settings": {"model": self.settings.data["model"]},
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
                    controller.start(str(body.get("path", "")), force=bool(body.get("force")))
                elif path == "/api/pick":
                    return self._json({"path": controller.pick_file()})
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

    controller.window = webview.create_window(
        "ProofLens", url, width=1440, height=920, min_size=(960, 600))
    webview.start()
    return 0


if __name__ == "__main__":
    sys.exit(main())
