"""ProofLens desktop app.

A small local web server does the work and a native window shows it:

  - the server (this file) runs Lean and the model in a background thread and
    exposes a handful of JSON endpoints;
  - the window (pywebview, i.e. the system's WebView2) displays app.html, which
    polls those endpoints and embeds the generated proof page.

Everything stays on this machine: the server listens on 127.0.0.1 only and
rejects requests that do not carry the token it hands to its own page. As it opens
the packaged app asks GitHub for the number of the latest version (updates.py),
unless the user has switched that off.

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

from .ahead import Ahead
from .backends import (DEFAULT_OLLAMA_MODEL, DEFAULT_SPENDING_LIMIT, SUMMARY_COST, SUMMARY_COST_MOST, SUMMARY_MAX_TOKENS,
                       BackendError, Budget, ClaudeBackend, NotReady, OllamaBackend, let_go_of_models)
from .explain import (AUDIENCES, ExplainError, careful_check, careful_left, explain_document, explainable, missing_parts,
                      OVERVIEW, valid_cached, wants_overview, saved_readings)
from .extract import (ExtractError, MathlibNeeded, app_data_dir, build_extractor, check, extractor_is_built,
                      find_lake, header_of, load_ahead, mathlib_ready, resolve_env, setup_mathlib)
from . import __version__, firstrun, safely, stopping, updates
from .accuracy import careful_note
from .export import FORMATS, ExportError, default_name, export
from .model import build_document
from .render import render
from .stopping import Stopped

HERE = Path(__file__).resolve().parent
SHELL = HERE / "app.html"
VENDOR = HERE / "vendor"
MAX_RECENT = 8
MAX_LIMIT = 100  # dollars: a spending limit above this is taken for a slip of the pen
# A file with more proofs than this is not explained whole unasked: the reader picks
# the proofs, or asks for all of them.
AUTO_LIMIT = 8
# Seconds the default local model takes for one part of a proof, for one reader, measured
# over 49 proofs. Only the first estimate uses it: after that a run goes by its own pace.
SECONDS_PER_PART = 25
# Seconds the default local model reasons about one sentence in the careful check, measured over 901.
SECONDS_PER_CAREFUL = 30
READER_NAMES = {"mathematician": "Mathematician", "lean_learner": "Learning Lean",
                "undergraduate": "Undergraduate"}


class Settings:
    def __init__(self, path: Path):
        self.path = path
        # "reader": the reading in view, written first. "readers": "one" writes only that
        # reading, "all" goes on to the other two.
        # "summaries": who writes "In short", the local model or (paid, if chosen) Claude.
        # "updates": whether to look for a newer version as the app opens.
        self.data = {"model": DEFAULT_OLLAMA_MODEL, "recent": [], "reader": AUDIENCES[0], "readers": "one",
                     "summaries": "local", "claudeLimit": DEFAULT_SPENDING_LIMIT, "updates": True}
        self.aside: Path | None = None  # where damaged settings were put, until the user is told
        self.data.update(self._on_disk())  # nothing there on a first run, or if it was damaged
        self._was = json.loads(json.dumps(self.data))

    def _on_disk(self) -> dict:
        try:
            data, aside = safely.read_json(self.path)
        except OSError:
            return {}
        self.aside, data = aside or self.aside, data or {}
        recent = data.get("recent")
        data["recent"] = [r for r in recent if isinstance(r, str)] if isinstance(recent, list) else []
        return data

    def save(self) -> None:
        """Save what was changed here. Another window may have changed something else meanwhile,
        or opened other files."""
        disk = self._on_disk()
        mine = {k: v for k, v in self.data.items() if k not in disk or v != self._was.get(k)}
        ours = self.data["recent"]
        recent = (ours + [r for r in disk.get("recent", []) if r not in ours])[:MAX_RECENT]
        safely.write_text(self.path, json.dumps({**disk, **mine, "recent": recent}, indent=1))
        self._was = json.loads(json.dumps(self.data))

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
        self.leaving = threading.Event()  # an update is about to replace the program: the app has to end
        self.updates = updates.Updater(self.data_dir / "updates", self.leave)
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
        self._claude: ClaudeBackend | None = None
        limit = self.settings.data.get("claudeLimit")
        if isinstance(limit, bool) or not isinstance(limit, (int, float)) or not 0 < limit <= MAX_LIMIT:
            limit = self.settings.data["claudeLimit"] = DEFAULT_SPENDING_LIMIT
        self.budget = Budget(limit)  # what this run of the app may spend, whatever files it opens
        # With Claude chosen: who writes the summary of a (proof, reader) pair of this file:
        # "claude", "local" or "none". A pair that is not here has to be asked about first.
        self.paid: dict[tuple[str, str], str] = {}
        self.asked: list[tuple[str, str]] = []  # the pairs the window is asking about now
        self.again_summary: set[tuple[str, str]] = set()  # pairs whose summary alone is to be written anew
        self.careful: tuple[str, str] | None = None  # the pair whose sentences are being checked carefully now
        self._careful_pace = [0, 0.0]  # sentences checked so since the app started, and the seconds they took
        self._hold: safely.Lock | None = None  # on the open file's folder: one window at a time writes there
        self._source: dict | None = None  # the open file as Lean read it, to notice when it changes
        # The windows that keep their files in the same folder have one Ollama between them.
        self.shares = "ProofLens-" + hashlib.sha256(str(self.data_dir.resolve()).lower().encode("utf-8")).hexdigest()[:16]
        stopping.join(self.shares)
        self.ahead = Ahead()  # a Lean that has loaded Mathlib before there is a file to check
        self.exported: Path | None = None  # the last document written, which may be shown in its folder
        self.job = {"state": "idle", "file": None, "message": "", "done": 0, "total": 0, "left": None,
                    "version": 0, "generation": 0, "error": None, "summary": None, "proofs": None, "question": None, "waitsFor": False, "local": True,
                    "careful": None, "notice": None}

    # ---- environment ------------------------------------------------------

    def backend(self) -> OllamaBackend:
        # The model does not reason before it writes: with the default model that took
        # many minutes per proof and often ran out of room mid-answer.
        return OllamaBackend(self.settings.data["model"], think=False)

    def reasoning_backend(self) -> OllamaBackend:
        """For the careful check of finished sentences, where reasoning is what makes the difference."""
        return OllamaBackend(self.settings.data["model"], think=True)

    def summaries(self) -> ClaudeBackend | None:
        """What writes the summaries, if the user has chosen Claude for them. Everything else
        is written by the local model whatever is chosen here."""
        if self.settings.data.get("summaries") != "claude":
            return None
        if self._claude is None:
            self._claude = ClaudeBackend(budget=self.budget, max_tokens=SUMMARY_MAX_TOKENS)
        return self._claude

    def _summary_by(self, pair: tuple[str, str]) -> str | None:
        """Who writes the summary of this pair; None while that is still to be asked."""
        return self.paid.get(pair) if self.settings.data.get("summaries") == "claude" else "local"

    def _due(self, pair: tuple[str, str], thm) -> tuple[int, bool]:
        """What a pair still needs: how many parts of its steps, and whether its summary."""
        again = pair in self.again
        missing = [part for part, _ in missing_parts(self.result["theorems"].get(pair[0]), thm, [pair[1]])]
        steps = len(thm.subproofs()) if again else len([part for part in missing if part != OVERVIEW])
        return steps, wants_overview(thm) and (again or OVERVIEW in missing or pair in self.again_summary)

    def _weigh(self) -> None:
        """Before anything is paid for: if the queue holds more than one summary for Claude that
        nobody has agreed to, ask. Until there is an answer they wait, and the steps are written.
        Call with the lock held, after every change of what is to be written."""
        self.job["question"] = None
        if self.doc is None or self.settings.data.get("summaries") != "claude":
            self.asked = []
            return
        proofs = {t.id: t for t in explainable(self.doc)}
        open_ = [pair for reader in self._readers() for tid in self.wanted
                 if tid in proofs and ((pair := (tid, reader)) not in self.gave_up or pair in self.asked)
                 and pair not in self.paid and self._due(pair, proofs[tid])[1]]
        if len(open_) == 1 and open_[0] not in self.asked:
            self.paid[open_[0]] = "claude"
            open_ = []
        self.asked = open_
        if open_:
            self.job["question"] = {"summaries": len(open_), "proofs": len({tid for tid, _ in open_}),
                                    "cost": round(len(open_) * SUMMARY_COST, 2),
                                    "each": SUMMARY_COST, "most": SUMMARY_COST_MOST}

    def answer(self, choice: str, count: int) -> None:
        """The user's answer to the question `_weigh` put: who writes those summaries this time.
        `count` is the number the window showed; if it has changed since, nothing is begun."""
        if choice not in ("claude", "local", "none"):
            raise ValueError("Choose Claude, the local model or no summaries.")
        with self._lock:
            if not self.asked or count != len(self.asked):
                raise ValueError("What is to be summarised has changed. Look at the question again.")
            self.paid.update({pair: choice for pair in self.asked})
            if choice == "none":
                self.again_summary -= set(self.asked)
            else:  # also where the steps could not be written meanwhile: the summary was agreed to
                self.gave_up -= set(self.asked)
            self.asked, self.job["question"] = [], None
            started = choice != "none" and bool(self._queue()) and self._kick()
        if not started:
            self._show()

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
        loaded = False
        if ollama:
            try:
                loaded = backend.in_memory(timeout=3)
            except BackendError:
                loaded = True  # not known, so nothing is said about it
        result = {
            "lean": lean,
            "mathlib": mathlib_ready(),
            "ollama": ollama,
            "ollamaInstalled": ollama or firstrun.find_ollama() is not None,
            # Embedding models cannot write text, so they are not offered.
            "models": sorted(m for m in installed if "embed" not in m),
            "modelReady": backend.has_model(installed),
            "modelLoaded": loaded,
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
                steps, summary = self._due(pair, proofs[tid])
                missing = steps + (summary and self._summary_by(pair) in ("claude", "local"))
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
                name = self.doc.theorem(self.now[0]).label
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
            self.paid, self.asked, self.again_summary = {}, [], set()
            self.job.update(state="running", file=str(file), done=0, total=0, left=None, error=None, waitsFor=False,
                            summary=None, proofs=None, question=None, careful=None, notice=None, generation=self.job["generation"] + 1,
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
        safely.write_text(file, text + "\n")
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
            one = ids != "all" and len(ids) == 1  # a proof asked for by itself: no need to ask back
            if ids == "all":
                ids = known
                self.wanted = list(known)
            else:
                ids = [i for i in ids if i in known]
                self.wanted = ids + [i for i in self.wanted if i not in ids]
            if again:
                self.job["careful"] = None  # what it said was about the sentences now to be replaced
                self.again |= {(i, r) for i in ids for r in self._readers()}
            self.gave_up -= {(i, r) for i in ids or known for r in AUDIENCES}
            if one and ids:
                self.paid.update({(ids[0], r): "claude" for r in self._readers()})  # asked for by name
            self._weigh()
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
            self._weigh()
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

    def _show(self, over: bool = False) -> None:
        """Put the page on screen as things now stand. `over`: the work is, though it has not been
        said yet. The last page comes first, since whoever hears that it is done, the window or an
        export, takes what is there for the result."""
        with self._render:
            doc, out = self.doc, self.out
            if doc is None or out is None:
                return
            result = valid_cached(doc, out / "explanations.json")
            with self._lock:
                self.result = result
                running = self.job["state"] == "running" and self.careful is None and not over
                waiting: dict[str, list[str]] = {}
                for tid, reader, _ in self._queue() if running else []:
                    waiting.setdefault(tid, []).append(reader)
                state = {"waiting": waiting, "now": list(self.now) if self.now and running else None,
                         "careful": list(self.careful) if self.careful else None}
            self.page_data = render(doc, result, out / "page.html", pending=running,
                                    katex_base="/vendor/katex", app=state)
            self.page = out / "page.html"
            with self._lock:
                self.job.update(version=self.job["version"] + 1, proofs=self._proofs())

    def _show_last(self) -> None:
        """The last page of work that ended otherwise than well: if even that cannot be drawn, what
        went wrong still has to be said, and the window must not wait for ever."""
        try:
            self._show(over=True)
        except Exception:
            pass

    def _hold_on_to(self, file: Path, out: Path) -> None:
        """Have this file to ourselves. Two windows writing its readings would each save what
        they have, and so undo what the other wrote."""
        lock = safely.Lock(out / "open.lock")
        if self._hold is not None and self._hold.path == lock.path:
            return
        self._let_go()
        if not lock.take():
            raise ExtractError(f"{file.name} is open in another ProofLens window, and its explanations are written there. "
                               "Go on in that window, or close it and open the file here again.")
        self._hold = lock
        safely.clear_leftovers(out, older=0)

    def _let_go(self) -> None:
        if self._hold is not None:
            self._hold.release()
            self._hold = None

    def _damaged(self, out: Path) -> None:
        """Say so if the saved readings cannot be read, and keep what is there under another name."""
        said = []
        if self.settings.aside is not None:
            said.append("ProofLens's settings could not be read, because the file that held them is damaged. They are back to "
                        "what they were when ProofLens was new: look at the model and the other choices before you go on.")
            self.settings.aside = None
        aside = saved_readings(out / "explanations.json")[1]
        if aside is not None:
            said.append("The explanations saved for this file could not be read: the file that held them is damaged, "
                             "as can happen when a computer goes down while saving. They have to be written again. "
                             f"The damaged file is kept as {aside}")
        if said:
            self._set(notice=" ".join(said))

    def _file_now(self) -> str:
        """Whether the open file is still what Lean read: "", "changed" or "gone"."""
        source = self._source
        if source is None or self.doc is None:
            return ""
        try:
            stat = source["path"].stat()
            if (stat.st_mtime_ns, stat.st_size) != source["seen"]:
                now = hashlib.sha256(source["path"].read_bytes()).hexdigest()
                source.update(seen=(stat.st_mtime_ns, stat.st_size), now="" if now == source["hash"] else "changed")
        except FileNotFoundError:
            source.update(seen=None, now="gone")
        except OSError:
            pass  # held by the program that is saving it: looked at again in a second
        return source["now"]

    def leave(self) -> None:
        """End the app from within, as closing the window does."""
        self.leaving.set()
        if self.window is not None:
            self.window.destroy()

    def update(self, what: str) -> None:
        """What the window asks for about newer versions."""
        acts = {"check": self.updates.check, "install": self.updates.install, "stop": self.updates.stop,
                "page": self.updates.show}
        if what not in acts:
            raise ValueError("Unknown thing to do about updates.")
        acts[what]()

    def close(self) -> None:
        """The window is closed. What is saved is saved; the model is not needed any more. An Ollama
        that a ProofLens started ends with the last window. Any other is left running, since other
        programs may use it, but without our model in its memory."""
        self._stop.set()
        self.stop_setup()
        self.updates.stop()
        self.ahead.let_go(for_good=True)
        end = time.monotonic() + 3  # until the model has been told to stop writing
        while self.job["state"] == "running" and time.monotonic() < end:
            time.sleep(0.05)
        if not stopping.at_work(self.shares):
            let_go_of_models()

    def load_ahead(self) -> None:
        """Have Lean load Mathlib in the background, as the last file that needed it imports it, so
        that the next one is checked within seconds. Nothing depends on it: if it cannot be done,
        that file is checked in the ordinary way, and what is wrong is said then."""
        def work() -> None:
            try:
                load_ahead(self.ahead, self.settings.data.get("imports") or "import Mathlib")
            except (ExtractError, OSError, ValueError, Stopped):
                pass

        threading.Thread(target=work, daemon=True).start()

    def _run(self, file: Path, force: bool) -> None:
        key = hashlib.sha1(str(file.resolve()).lower().encode("utf-8")).hexdigest()[:10]
        out = self.data_dir / "cache" / f"{file.stem}-{key}"
        try:
            self.settings.remember(str(file))
            self.page = None
            self._hold_on_to(file, out)
            env = resolve_env(file)  # raises MathlibNeeded if Mathlib must be downloaded first
            if not extractor_is_built(env.toolchain):
                self._set(message="Preparing Lean for first use. This can take a minute…")
                build_extractor(env.toolchain, self._stop.is_set)
            if env.kind != "core":
                self._set(message=f"Checking the proofs with Lean ({env.describe()}). "
                                  "Loading the library can take a minute after the computer starts, "
                                  "less from then on")
            trace, text = check(file, out / "trace.json", env, self._stop.is_set, reuse=not force, ahead=self.ahead)
            if env.kind == "mathlib":
                self.settings.data["imports"] = header_of(file)
                self.settings.save()
                self.load_ahead()  # for the next file, or for this one once it is edited
            doc = build_document(trace, text)
            todo = explainable(doc)
            self._damaged(out)
            self._source = {"path": file, "hash": trace.get("sourceHash"), "seen": None, "now": ""}
            saved = valid_cached(doc, out / "explanations.json")
            with self._lock:
                self.doc, self.out, self.result = doc, out, saved
                # A short file is explained whole. In a long one, only what was asked for before.
                self.wanted = [t.id for t in todo if len(todo) <= AUTO_LIMIT or t.id in saved["theorems"]]
                if force:
                    self.again = {(tid, reader) for tid in self.wanted for reader in self._readers()}
                self._weigh()
                self._set(message="Writing the explanations…")
        except Stopped:
            # Lean had not finished, so there is nothing to show: back to the opening screen.
            self._let_go()
            self._set(state="idle", file=None, message="")
            self.load_ahead()  # the one that waited may have been ended with it
            return
        except MathlibNeeded as e:
            self._let_go()
            # Not an error: the window offers the download and reopens the file after it.
            self._set(state="needs_mathlib", message="", error=str(e))
            return
        except (ExtractError, OSError, ValueError) as e:
            self._let_go()
            gone = not isinstance(e, ExtractError) and not file.exists()
            self._set(state="error", message="", error=f"The file is no longer there: {file}. It was moved, renamed or "
                                                       "deleted. Open it from where it is now." if gone else str(e))
            return
        except Exception as e:  # a bug: report it in the window instead of dying silently
            self._let_go()
            self._set(state="error", message="", error=f"Unexpected error: {e!r}")
            return
        self._work()

    def _work(self) -> None:
        """Write what is in the queue, one (proof, reader) pair at a time, until it is empty."""
        doc, out = self.doc, self.out

        wrote = False  # whether anything of the pair in hand has been written
        summary_anew = False  # whether its summary was to replace an older one

        def report(event: dict) -> None:
            nonlocal wrote
            if event["type"] == "overview_failed" and summary_anew:
                self.again_summary.add(self.now)  # the older one stands; tried again when asked
                self.gave_up.add(self.now)
            if event["type"] == "part":
                wrote = True
                with self._lock:
                    self._done += 1
                    self._pace[0] += 1
                    self._pace[1] += event["seconds"]
                self._show()  # each part is on screen as soon as it is written
                self._progress()

        def finish(state: str, error: str | None = None, waits: bool = False) -> None:
            with self._lock:
                self.now = None
                self.job["waitsFor"] = waits
                self.job.update(state=state, message="", left=None, error=error, summary=self._summary())

        try:
            backend = None
            while True:
                with self._lock:
                    waiting = bool(self._queue())
                if not waiting:
                    self._show(over=True)
                with self._lock:
                    queue = self._queue()  # something may have been asked for meanwhile
                    if not queue:
                        if waiting:
                            continue  # taken back: the last page is still to be drawn
                        finish("done")
                        break
                    tid, reader, _ = queue[0]
                    self.now = pair = (tid, reader)
                    by = self._summary_by(pair)
                    steps, summary = self._due(pair, doc.theorem(tid))
                    # The summary waits while it is being asked about, and the steps go on.
                    which = "all" if by in ("claude", "local") else "steps"
                    force = pair in self.again
                    if force:
                        self.again.discard(pair)
                        if summary and by is None:
                            self.again_summary.add(pair)
                    elif summary and which == "all" and pair in self.again_summary:
                        force, which = True, "overview"
                    wrote, summary_anew = False, force and summary and which != "steps"
                    if which != "steps":
                        self.again_summary.discard(pair)
                    self.job["local"] = by != "claude" or steps > 0  # else only Claude is asked, and no model loaded
                self._show()  # Lean's own steps are on screen within seconds, and what is being written
                self._progress()
                backend = backend or self.backend()
                explain_document(doc, out / "explanations.json", backend, force=force, only=[tid],
                                 audiences=[reader], report=report, should_stop=self._stop.is_set,
                                 summaries=self.summaries() if by == "claude" else None, which=which)
                self._show()
                if missing_parts(self.result["theorems"].get(tid), doc.theorem(tid), [reader], which):
                    self.gave_up.add((tid, reader))  # not tried again until it is asked for
        except Stopped:
            if summary_anew and not wrote:
                self.again_summary.add(self.now)  # stopped before the new summary was there
            self._show_last()
            finish("stopped")
        except (ExplainError, BackendError, OSError, ValueError) as e:
            if summary_anew and not wrote:
                self.again_summary.add(self.now)
            # What Lean produced stays; the error is shown above it.
            self._show_last()
            finish("error", str(e), isinstance(e, NotReady) or isinstance(e.__cause__, NotReady))
        except Exception as e:  # a bug: report it in the window instead of dying silently
            self._show_last()
            finish("error", f"Unexpected error: {e!r}")

    def _summary(self) -> dict:
        """What the toolbar says of the file once nothing is being written."""
        doc, final = self.doc, self.result
        return {"proofs": len(doc.theorems),
                "explained": sum(1 for t in final["theorems"].values() if t.get("subproofs")),
                "flagged": sum(len(t.get("findings", [])) for t in final["theorems"].values()),
                "skipped": len(doc.theorems) - len(explainable(doc)),
                "unproved": sum(1 for t in doc.theorems if t.status in ("error", "incomplete")
                                or any(r["kind"] == "unproved" for r in t.rests))}

    # ---- the careful check --------------------------------------------------

    def _careful_seconds(self) -> float:
        """A sentence takes from 6 seconds to over a minute, so the usual figure counts for ten
        sentences: one slow one must not make the time left jump."""
        sentences, seconds = self._careful_pace
        return (10 * SECONDS_PER_CAREFUL + seconds) / (10 + sentences)

    def check_carefully(self, tid: str, reader: str) -> None:
        """Have the model reason once more about every sentence of one reading of one proof.
        It is slow, so it runs only when asked for, and nothing else is written meanwhile."""
        with self._lock:
            if self.job["state"] == "running" or self.doc is None:
                raise ValueError("ProofLens is still at work on the open file. Wait until it is done, or press Stop first.")
            total = careful_left(self.result["theorems"].get(tid), reader) if reader in AUDIENCES else 0
            if not total:
                raise ValueError("There is no sentence of this reading left to check.")
            before = self.job["state"]
            self._stop.clear()
            self.careful = (tid, reader)
            name = self.doc.theorem(tid).label
            self.job.update(state="running", careful=None, done=0, total=total, left=round(total * self._careful_seconds()),
                            message=f"Careful check of {name} ({READER_NAMES[reader]} reading)")
            threading.Thread(target=self._check, args=(before, name, total), daemon=True).start()

    def _check(self, before: str, name: str, total: int) -> None:
        tid, reader = self.careful
        told = {"name": name, "reader": READER_NAMES[reader], "checked": 0, "turnedDown": 0, "noAnswer": 0,
                "left": total, "error": None}

        def report(event: dict) -> None:
            with self._lock:
                told["checked"] += 1
                told["left"] -= 1
                told["turnedDown"] += event["turned_down"]
                told["noAnswer"] += not event["answered"]
                self._careful_pace[0] += 1
                self._careful_pace[1] += event["seconds"]
                self.job.update(done=told["checked"], left=round(told["left"] * self._careful_seconds()))
            if event["turned_down"]:
                self._show()  # what Lean recorded is on screen in its place at once

        self._show()
        try:
            careful_check(self.doc, self.out / "explanations.json", self.reasoning_backend(), tid, reader, report, self._stop.is_set)
        except Stopped:
            pass  # what was checked is kept, and the rest can be checked later
        except (ExplainError, BackendError, OSError, ValueError) as e:
            told["error"] = str(e)
        except Exception as e:  # a bug: report it in the window instead of dying silently
            told["error"] = f"Unexpected error: {e!r}"
        self.careful = None
        self._show_last()
        with self._lock:
            # As it stood before: a file whose writing had been stopped can still be gone on with.
            self.job.update(state=before, message="", left=None, careful=told)
            self.job["summary"] = self._summary()
            if before == "done" and self._queue():
                self._kick()  # asked for in the meantime

    def download_mathlib(self) -> None:
        """Download Mathlib in the background, then reopen the file that needed it."""
        with self._lock:
            if self.job["state"] == "running":
                raise ValueError("Still working. Stop the current job first.")
            file = self.job["file"]
            self._stop.clear()
            self.job.update(state="running", done=0, total=0, left=None, error=None, summary=None,
                            message="Starting the Mathlib download…")
        self.ahead.let_go()  # a program that has a file open keeps it from being replaced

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
                    firstrun.start_ollama(report, self.shares)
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
                # The explanations that stopped for want of this are taken up again by themselves.
                go_on = state == "done" and what != "lean" and self.job["state"] == "error" and self.job["waitsFor"]
            if go_on and self.checks(fresh=True)["modelReady"]:
                try:
                    self.explain([])
                except ValueError:
                    pass  # something else was begun meanwhile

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

    def _choose_summaries(self, choice: str) -> None:
        """Who writes the summaries from now on. Those already written stay as they are."""
        before = self.settings.data.get("summaries")
        self.settings.data["summaries"] = choice
        try:
            if (claude := self.summaries()) is not None:
                claude.prepare()  # sends nothing: it only looks whether there is a key
        except BackendError as e:
            self.settings.data["summaries"] = before
            raise ValueError(f"Claude cannot write the summaries: {e}") from e
        self.gave_up.clear()  # what one could not write the other may
        self.paid.clear()

    def _change_limit(self, limit) -> None:
        if isinstance(limit, bool) or not isinstance(limit, (int, float)) or not 0 < limit <= MAX_LIMIT:
            raise ValueError(f"The spending limit is an amount in dollars, more than 0 and at most {MAX_LIMIT}.")
        self.settings.data["claudeLimit"] = limit
        if limit > self.budget.limit:
            self.gave_up.clear()  # summaries there was no room for
        self.budget.change(limit)

    def update_settings(self, changes: dict) -> None:
        if isinstance(changes.get("model"), str) and changes["model"].strip():
            self.settings.data["model"] = changes["model"].strip()
        started = True
        with self._lock:
            if changes.get("summaries") in ("local", "claude"):
                self._choose_summaries(changes["summaries"])
            if changes.get("readers") in ("one", "all"):
                self.settings.data["readers"] = changes["readers"]
            if isinstance(changes.get("updates"), bool):
                self.settings.data["updates"] = changes["updates"]
            if "claudeLimit" in changes:
                self._change_limit(changes["claudeLimit"])
            self._weigh()
            if {"readers", "summaries", "claudeLimit"} & set(changes):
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
        job["fileNow"] = self._file_now()
        job["stopping"] = job["state"] == "running" and self._stop.is_set()
        return {
            "job": job,
            "hasPage": self.page is not None and self.page.exists(),
            "checks": self.checks(),
            "setup": dict(self.setting_up),
            "settings": {"model": self.settings.data["model"], "reader": self.settings.data["reader"],
                         "readers": self.settings.data.get("readers", "one"),
                         "summaries": self.settings.data.get("summaries", "local"),
                         "claudeLimit": self.budget.limit,
                         "updates": self.settings.data.get("updates") is not False},
            "update": self.updates.status(),
            "carefulSeconds": self._careful_seconds(),
            "spent": self.budget.spent,
            "limitHit": self.budget.hit,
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
                html = SHELL.read_text(encoding="utf-8").replace("__TOKEN__", token).replace(
                    "__CAREFUL__", careful_note()).replace("__VERSION__", __version__)
                return self._send(200, html.encode("utf-8"), "text/html; charset=utf-8")
            if path == "/page":
                if controller.page is None or not controller.page.exists():
                    return self._json({"error": "no page yet"}, 404)
                return self._send(200, safely.read_bytes(controller.page), "text/html; charset=utf-8")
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
                elif path == "/api/careful":
                    controller.check_carefully(str(body.get("id", "")), str(body.get("reader", "")))
                elif path == "/api/summaries":
                    count = body.get("count")
                    controller.answer(str(body.get("choice", "")), count if isinstance(count, int) else -1)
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
                elif path == "/api/update":
                    controller.update(str(body.get("what", "")))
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
    safely.clear_leftovers(controller.data_dir)
    safely.clear_leftovers(controller.data_dir / "pasted")
    threading.Thread(target=safely.clear_temporary, daemon=True).start()
    server = make_server(controller, args.port)
    url = f"http://127.0.0.1:{server.server_address[1]}/"
    threading.Thread(target=server.serve_forever, daemon=True).start()
    controller.load_ahead()
    if updates.program_folder() is not None:  # run from source it is updated with git
        controller.updates.at_start(look=controller.settings.data.get("updates") is not False)
    if args.file:
        try:
            controller.start(args.file)
        except ValueError as e:
            controller._set(state="error", error=str(e))

    if args.no_window:
        print(url, flush=True)
        try:
            while not controller.leaving.wait(3600):
                pass
        except KeyboardInterrupt:
            pass
        controller.close()
        return 0

    import webview

    width, height = window_size()
    controller.window = webview.create_window(
        "ProofLens", url, width=width, height=height, min_size=(min(960, width), min(600, height)))
    webview.start()
    controller.close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
