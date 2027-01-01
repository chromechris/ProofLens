"""Checks the app's job runner and local server, with Lean and the model replaced by stand-ins."""
import json
import re
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

import pytest

from prooflens import app as app_module, safely
from prooflens.app import Controller, Settings, make_server
from prooflens.backends import AnswerError, BackendError, NotReady
from prooflens.explain import REVIEW_SCHEMA

ROOT = Path(__file__).resolve().parent.parent
SAMPLE = ROOT / "examples" / "Basics.lean"


class FakeModel:
    """Answers every request with one item for each line it was asked to restate."""
    name = "fake model"
    cache_key = "fake"

    def __init__(self, fail: bool = False, cut_off: str | None = None):
        self.calls = 0
        self.fail = fail
        self.cut_off = cut_off  # name of a theorem this model cannot finish

    def installed_models(self, timeout=10):
        return ["fake:latest"]

    def has_model(self, installed):
        return True

    def in_memory(self, timeout=10):
        return True

    def prepare(self):
        if self.fail:
            raise BackendError("could not reach Ollama")

    def complete(self, system, context, turns, schema):
        self.calls += 1
        if self.cut_off and context.startswith(f"THEOREM {self.cut_off}\n"):
            raise AnswerError("the answer was cut off")
        if schema is REVIEW_SCHEMA:
            return {"says": "", "check": "", "verdict": "supported", "problem": ""}
        lines = re.findall(r"^(\d+)\. (?:\(inside[^)]*\) )?\[step:", context, flags=re.M)
        return {"title": "A fake title",
                "items": [{"lines": [int(n)], "text": "It remains to check this."} for n in lines]}


@pytest.fixture
def controller(tmp_path, monkeypatch):
    trace = json.loads((ROOT / "tests/fixtures/Basics.trace.json").read_text(encoding="utf-8"))

    def fake_check(lean_file, trace_path, env=None, should_stop=None, reuse=False, ahead=None):
        trace_path.parent.mkdir(parents=True, exist_ok=True)
        return trace, lean_file.read_text(encoding="utf-8")

    monkeypatch.setattr(app_module, "check", fake_check)
    monkeypatch.setattr(app_module, "extractor_is_built", lambda toolchain=None: True)
    monkeypatch.setattr(app_module, "find_lake", lambda: "lake")
    c = Controller(tmp_path)
    c.model = FakeModel()
    c.backend = lambda: c.model
    return c


def wait(controller):
    deadline = time.monotonic() + 20
    while controller.job["state"] == "running":
        assert time.monotonic() < deadline, "the job did not finish"
        time.sleep(0.02)
    time.sleep(0.05)  # the page is drawn once more after the job's state is set
    while controller.doc is not None and controller.page is None and time.monotonic() < deadline:
        time.sleep(0.02)  # ... which takes longer on a busy machine
    return controller.job


def run(controller, force=False):
    controller.start(str(SAMPLE), force=force)
    return wait(controller)


def page_data(controller):
    return json.loads(re.search(r'<script id="data" type="application/json">(.*?)</script>',
                                safely.read_bytes(controller.page).decode("utf-8"), re.S).group(1))


def readers_written(controller):
    """For each proof, the readers every part of it has sentences for."""
    return {tid: sorted({a for part in entry["subproofs"].values() for a in READERS if a in part})
            for tid, entry in page_data(controller)["explanations"].items()}


READERS = ("mathematician", "lean_learner", "undergraduate")


def test_opening_a_file_explains_every_proof(controller):
    job = run(controller)
    assert job["state"] == "done", job["error"]
    assert job["summary"] == {"proofs": 5, "explained": 5, "flagged": 0, "skipped": 0, "unproved": 0}
    assert job["done"] == job["total"] == 6  # the parts of the five proofs, for the one reader in view
    assert job["proofs"] == {"all": 5, "wanted": 5, "allSeconds": 0}
    page = safely.read_bytes(controller.page).decode("utf-8")
    assert "It remains to check this." in page and "/vendor/katex/katex.min.js" in page
    assert "A fake title" not in page  # fixed code writes the titles
    assert '"pending": false' in page
    assert controller.settings.data["recent"] == [str(SAMPLE)]


def test_second_open_reuses_saved_explanations_without_the_model(controller):
    run(controller)
    controller.model = FakeModel(fail=True)  # as if Ollama were not running
    job = run(controller)
    assert job["state"] == "done" and controller.model.calls == 0
    assert "It remains to check this." in safely.read_bytes(controller.page).decode("utf-8")


def test_model_failure_still_shows_what_lean_produced(controller):
    controller.model = FakeModel(fail=True)
    job = run(controller)
    assert job["state"] == "error" and "could not reach Ollama" in job["error"]
    page = safely.read_bytes(controller.page).decode("utf-8")
    assert "zero_add" in page and '"pending": false' in page


def test_proof_the_model_cannot_finish_is_shown_in_exact_lines(controller):
    controller.model = FakeModel(cut_off="and_swap")
    job = run(controller)
    assert job["state"] == "done" and job["done"] == 6
    # Two of the 4 steps of and_swap, each shown exactly; its goal, what it assumes and how it splits are
    # said by fixed code as ever, and the other proofs are untouched.
    assert job["summary"] == {"proofs": 5, "explained": 5, "flagged": 2, "skipped": 0, "unproved": 0}
    data = json.loads(re.search(
        r'<script id="data" type="application/json">(.*?)</script>',
        safely.read_bytes(controller.page).decode("utf-8"), re.S).group(1))
    assert data["failed"] == {}
    swap = data["explanations"]["t1"]
    goal, *steps = swap["subproofs"]["t1"]["mathematician"]
    assert goal["fixed"] and [bool(it.get("exact")) for it in steps] == [False, False, True, True] and steps[0]["fixed"] and steps[1]["fixed"]
    assert "no usable answer" in swap["findings"][0]["problem"]
    assert not any(e["findings"] for tid, e in data["explanations"].items() if tid != "t1")

    controller.model = FakeModel()  # asked to explain again, only then is the model tried anew
    job = run(controller, force=True)
    assert job["summary"]["flagged"] == 0


def test_stale_explanations_are_not_shown_for_a_changed_proof(controller, monkeypatch):
    run(controller)
    trace = json.loads((ROOT / "tests/fixtures/Basics.trace.json").read_text(encoding="utf-8"))
    for tactic in trace["tactics"]:  # the first proof now has different goals
        if tactic["cmd"] == 1:
            for goal in tactic["goalsBefore"]:
                goal["target"] = goal["target"].replace("0 + n = n", "n + 0 = n")
    monkeypatch.setattr(app_module, "check", lambda lean_file, trace_path, env=None, should_stop=None, reuse=False, ahead=None: (
        trace, lean_file.read_text(encoding="utf-8")))
    controller.model = FakeModel(fail=True)
    run(controller)
    data = json.loads(re.search(
        r'<script id="data" type="application/json">(.*?)</script>',
        safely.read_bytes(controller.page).decode("utf-8"), re.S).group(1))
    assert "t0" not in data["explanations"]  # changed proof: old prose dropped
    assert set(data["explanations"]) == {"t1", "t2", "t3", "t4"}  # unchanged ones kept


def test_file_needing_mathlib_offers_the_download_then_reopens(controller, tmp_path, monkeypatch):
    from prooflens.extract import LeanEnv, MathlibNeeded

    downloaded = []

    def fake_resolve(file):
        if not downloaded:
            raise MathlibNeeded("This file imports Mathlib.")
        return LeanEnv("mathlib", tmp_path, "leanprover/lean4:v4.36.0")

    def fake_setup(report, should_stop=None):
        report("Downloading…")
        downloaded.append(True)

    monkeypatch.setattr(app_module, "resolve_env", fake_resolve)
    monkeypatch.setattr(app_module, "setup_mathlib", fake_setup)
    job = run(controller)
    assert job["state"] == "needs_mathlib" and "Mathlib" in job["error"]
    assert controller.page is None

    controller.download_mathlib()
    deadline = time.monotonic() + 20
    while controller.job["state"] == "running":
        assert time.monotonic() < deadline
        time.sleep(0.02)
    assert controller.job["state"] == "done", controller.job["error"]
    assert controller.job["summary"]["explained"] == 5


def test_rejects_files_that_are_not_lean(controller, tmp_path):
    other = tmp_path / "notes.txt"
    other.write_text("hello")
    with pytest.raises(ValueError, match=".lean"):
        controller.start(str(other))
    with pytest.raises(ValueError, match="not found"):
        controller.start(str(tmp_path / "missing.lean"))


@pytest.fixture
def server(controller):
    srv = make_server(controller)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{srv.server_address[1]}"
    token = re.search(r"const TOKEN = '([^']+)'", urllib.request.urlopen(base + "/").read().decode()).group(1)
    yield base, token
    srv.shutdown()


def call(url, token=None, body=None, host=None):
    headers = {"Content-Type": "application/json"}
    if token:
        headers["X-ProofLens"] = token
    if host:
        headers["Host"] = host
    data = json.dumps(body).encode() if body is not None else None
    try:
        with urllib.request.urlopen(urllib.request.Request(url, data=data, headers=headers)) as r:
            return r.status, json.loads(r.read())
    except urllib.error.HTTPError as e:
        return e.code, json.loads(e.read())


def test_api_needs_the_page_token(server):
    base, token = server
    assert call(base + "/api/status")[0] == 403
    assert call(base + "/api/status", token="wrong")[0] == 403
    assert call(base + "/api/open", body={"path": str(SAMPLE)})[0] == 403
    status, data = call(base + "/api/status", token=token)
    assert status == 200 and data["job"]["state"] == "idle" and data["checks"]["lean"] is True


def test_api_refuses_requests_for_another_host_name(server):
    base, token = server
    assert call(base + "/api/status", token=token, host="evil.example")[0] == 403


def test_api_reports_bad_input_and_serves_only_bundled_files(server):
    base, token = server
    status, data = call(base + "/api/open", token=token, body={"path": "C:/nope.lean"})
    assert status == 400 and "not found" in data["error"]
    with urllib.request.urlopen(base + "/vendor/katex/katex.min.js") as r:
        assert r.status == 200 and "javascript" in r.headers["Content-Type"]
    assert call(base + "/vendor/../app.py")[0] == 404
    assert call(base + "/page")[0] == 404  # nothing opened yet


def test_only_the_reading_in_view_is_written_and_another_when_it_is_looked_at(controller):
    run(controller)
    assert all(v == ["mathematician"] for v in readers_written(controller).values())
    first = controller.model.calls
    # The window now shows another reading: it is written for the same proofs, and the
    # first one is not written again.
    controller.set_reader("undergraduate")
    job = wait(controller)
    assert job["state"] == "done" and controller.settings.data["reader"] == "undergraduate"
    assert all(v == ["mathematician", "undergraduate"] for v in readers_written(controller).values())
    assert controller.model.calls == 2 * first
    controller.set_reader("mathematician")  # written already: nothing to do
    assert wait(controller)["state"] == "done" and controller.model.calls == 2 * first
    # Asked for all three: the last one follows.
    controller.update_settings({"readers": "all"})
    wait(controller)
    assert all(v == sorted(READERS) for v in readers_written(controller).values())
    # For a learner of Lean the model also tells the steps that fixed code says to the others: more to check.
    assert controller.model.calls > 3 * first


def test_a_stopped_job_keeps_every_part_and_goes_on_from_there(controller):
    model = controller.model
    answer = model.complete

    def stop_midway(system, context, turns, schema):
        if model.calls == 14:
            controller.stop()
        return answer(system, context, turns, schema)

    model.complete = stop_midway
    job = run(controller)
    assert job["state"] == "stopped"
    written = readers_written(controller)
    assert 0 < len([v for v in written.values() if v]) < 5  # the proofs finished by then are on the page
    spent = model.calls
    controller.set_reader("undergraduate")  # after a Stop, looking at another reading starts nothing
    assert wait(controller)["state"] == "stopped" and model.calls == spent
    controller.set_reader("mathematician")
    controller.explain([])  # "Continue"
    job = wait(controller)
    assert job["state"] == "done" and job["summary"]["explained"] == 5
    whole = FakeModel()
    controller.model = whole
    run(controller, force=True)
    # Only the part being written when it was stopped is written twice.
    assert whole.calls < model.calls < whole.calls + spent


def test_a_long_file_is_explained_proof_by_proof_as_asked(controller, monkeypatch):
    monkeypatch.setattr(app_module, "AUTO_LIMIT", 2)
    job = run(controller)
    assert job["state"] == "done" and controller.model.calls == 0
    assert job["proofs"]["all"] == 5 and job["proofs"]["wanted"] == 0 and job["proofs"]["allSeconds"] > 0
    data = page_data(controller)
    assert data["explanations"] == {} and data["app"] == {"waiting": {}, "now": None, "careful": None}
    with pytest.raises(ValueError):
        Controller(controller.data_dir).explain(["t1"])  # no file open
    controller.explain(["t1", "nonsense"])
    wait(controller)
    assert list(readers_written(controller)) == ["t1"] and controller.job["proofs"]["wanted"] == 1
    one = controller.model.calls
    controller.explain(["t1"], again=True)  # "Write again": that proof, that reading, and no other
    wait(controller)
    assert controller.model.calls == 2 * one and list(readers_written(controller)) == ["t1"]
    job = run(controller)  # opened again: what was asked for before is all that is wanted
    assert controller.model.calls == 2 * one and job["proofs"]["wanted"] == 1
    controller.explain("all")
    job = wait(controller)
    assert job["summary"]["explained"] == 5 and job["proofs"]["wanted"] == 5


def test_a_reading_the_model_cannot_write_is_not_tried_for_ever(controller, monkeypatch):
    from prooflens import explain as explain_module

    real = explain_module.explain_subproof
    broken = [True]

    def cannot(backend, thm, sub, audience, consts, should_stop=lambda: False):
        if thm.name == "and_swap" and broken[0]:
            raise AnswerError("the answer was cut off")
        return real(backend, thm, sub, audience, consts, should_stop)

    monkeypatch.setattr(explain_module, "explain_subproof", cannot)
    job = run(controller)
    assert job["state"] == "done" and job["summary"]["explained"] == 4
    data = page_data(controller)
    assert data["explanations"]["t1"]["failed"] == {"mathematician": "the answer was cut off"}
    assert data["explanations"]["t1"]["subproofs"] == {}
    broken[0] = False
    controller.explain(["t1"])  # "Try again"
    job = wait(controller)
    assert job["summary"]["explained"] == 5 and "failed" not in page_data(controller)["explanations"]["t1"]


def test_pasted_code_is_kept_as_a_file_and_explained(controller):
    with pytest.raises(ValueError, match="Paste some Lean"):
        controller.paste("  \n")
    controller.paste(SAMPLE.read_text(encoding="utf-8"), reader="lean_learner")
    job = wait(controller)
    assert job["state"] == "done" and job["summary"]["explained"] == 5
    kept = list((controller.data_dir / "pasted").glob("Pasted-*.lean"))
    assert len(kept) == 1 and job["file"] == str(kept[0])
    assert all(v == ["lean_learner"] for v in readers_written(controller).values())


def test_api_explains_what_the_page_asks_for_and_feeds_an_open_page(server, controller, monkeypatch):
    base, token = server
    monkeypatch.setattr(app_module, "AUTO_LIMIT", 2)
    assert call(base + "/page-data")[0] == 404
    assert call(base + "/api/explain", token=token, body={"ids": ["t0"]})[0] == 400  # no file yet
    assert call(base + "/api/open", token=token, body={"path": str(SAMPLE), "reader": "undergraduate"})[0] == 200
    wait(controller)
    assert call(base + "/api/explain", token=token, body={"ids": "t0"})[0] == 400
    assert call(base + "/api/explain", body={"ids": ["t0"]})[0] == 403
    assert call(base + "/api/explain", token=token, body={"ids": ["t0"], "reader": "undergraduate"})[0] == 200
    wait(controller)
    status, data = call(base + "/page-data")
    assert status == 200 and list(data["explanations"]) == ["t0"]
    assert "undergraduate" in data["explanations"]["t0"]["subproofs"]["t0"]
    status, state = call(base + "/api/status", token=token)
    assert state["settings"]["reader"] == "undergraduate" and state["settings"]["readers"] == "one"
    assert call(base + "/api/reader", token=token, body={"reader": "lean_learner"})[0] == 200
    wait(controller)
    assert "lean_learner" in call(base + "/page-data")[1]["explanations"]["t0"]["subproofs"]["t0"]
    assert call(base + "/api/paste", token=token, body={"text": ""})[0] == 400


def test_a_reading_is_exported_and_what_is_missing_can_be_set_up_from_the_window(controller, tmp_path, monkeypatch):
    run(controller)
    server = make_server(controller)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{server.server_address[1]}"
    token = re.search(r"const TOKEN = '([^']+)'", urllib.request.urlopen(base + "/").read().decode()).group(1)

    def call(path, body=None):
        req = urllib.request.Request(base + path, data=json.dumps(body).encode() if body is not None else None,
                                     headers={"Content-Type": "application/json", "X-ProofLens": token})
        try:
            return json.loads(urllib.request.urlopen(req).read())
        except urllib.error.HTTPError as e:
            return {"http": e.code, **json.loads(e.read())}

    try:
        # With no window to ask where, a document goes to the app's own folder.
        saved = call("/api/export", {"reader": "mathematician", "format": "md"})
        written = Path(saved["path"])
        assert written.parent == tmp_path / "exports" and written.name == "Basics - Mathematician reading.md"
        assert "## and_swap" in written.read_text(encoding="utf-8") and controller.exported == written
        exact = call("/api/export", {"reader": "exact", "format": "tex", "target": str(tmp_path / "mine" / "E")})
        assert Path(exact["path"]) == tmp_path / "mine" / "E.tex"
        refused = call("/api/export", {"reader": "undergraduate", "format": "html"})
        assert refused["http"] == 400 and "no proof here has the Undergraduate reading" in refused["error"]
        assert call("/api/export", {"reader": "exact", "format": "docx"})["http"] == 400

        # Setting up: the work is done in the background and told in the status.
        gate = threading.Event()

        def download(model, report, should_stop):
            report(f"Downloading {model}: 10%")
            gate.wait(5)

        monkeypatch.setattr(app_module.firstrun, "download_model", download)
        monkeypatch.setattr(app_module.firstrun, "find_ollama", lambda: None)
        assert call("/api/setup", {"what": "model"}) == {"ok": True}
        deadline = time.monotonic() + 5
        while call("/api/status")["setup"]["message"] == "Starting…" and time.monotonic() < deadline:
            time.sleep(0.02)
        status = call("/api/status")
        assert status["setup"] == {"what": "model", "state": "running", "message": "Downloading fake: 10%"} \
            or status["setup"]["message"].startswith("Downloading ")
        assert call("/api/setup", {"what": "lean"})["http"] == 400  # one thing at a time
        gate.set()
        while call("/api/status")["setup"]["state"] == "running" and time.monotonic() < deadline:
            time.sleep(0.02)
        assert call("/api/status")["setup"]["state"] == "done"

        def fails(report, shared):
            raise app_module.firstrun.SetupError("Ollama is not installed.")

        monkeypatch.setattr(app_module.firstrun, "start_ollama", fails)
        call("/api/setup", {"what": "ollama"})
        while call("/api/status")["setup"]["state"] == "running" and time.monotonic() < deadline:
            time.sleep(0.02)
        assert call("/api/status")["setup"] == {"what": "ollama", "state": "error", "message": "Ollama is not installed."}
        assert call("/api/setup", {"what": "everything"})["http"] == 400
        assert "ollamaInstalled" in call("/api/status")["checks"]
    finally:
        server.shutdown()


def test_claude_writes_the_summaries_only_where_the_user_chose_it(server, controller, monkeypatch):
    base, token = server
    asked = []

    class Claude:
        key = False

        def __init__(self, budget, max_tokens):
            self.budget = budget

        def prepare(self):
            if not self.key:
                raise BackendError("no key for the Claude API was found.")

    monkeypatch.setattr(app_module, "ClaudeBackend", Claude)
    monkeypatch.setattr(app_module, "explain_document", lambda *a, summaries=None, **k: asked.append(summaries))
    status = lambda: call(base + "/api/status", token)[1]
    assert status()["settings"]["summaries"] == "local" and status()["spent"] == 0
    run(controller)
    assert asked and set(asked) == {None}

    # Without a key the choice is refused, and why is said; the local model goes on writing.
    code, body = call(base + "/api/settings", token, {"summaries": "claude"})
    assert code == 400 and "no key for the Claude API" in body["error"]
    assert controller.settings.data["summaries"] == "local" and controller.summaries() is None

    Claude.key = True
    asked.clear()
    monkeypatch.setattr("prooflens.explain.OVERVIEW_MIN_STEPS", 1)
    assert call(base + "/api/settings", token, {"summaries": "claude"})[0] == 200
    assert wait(controller)["question"]["summaries"] == 5 and set(asked) <= {None}
    asked.clear()
    controller.answer("claude", 5)
    wait(controller)
    assert asked and all(isinstance(s, Claude) for s in asked)
    assert status()["settings"]["summaries"] == "claude"
    controller.budget.settle(0, 0.07)
    assert status()["spent"] == 0.07 and status()["settings"]["claudeLimit"] == 1.0
    assert Settings(controller.settings.path).data["summaries"] == "claude"
    assert call(base + "/api/settings", token, {"summaries": "local"})[0] == 200
    assert controller.summaries() is None


class PaidModel(FakeModel):
    """Stands in for Claude: a summary is a draft and its checks, 5 cents all told."""
    name, cache_key = "claude-opus-5-5 (Claude API)", "claude/x"

    def __init__(self, budget, max_tokens=0):
        super().__init__()
        self.budget, self.summaries, self.stop_at = budget, 0, None

    def check_room(self):
        self.budget.need(0.05)

    def complete(self, system, context, turns, schema):
        if schema is not REVIEW_SCHEMA:
            self.budget.hold(0.05)
            self.budget.settle(0.05, 0.05)
            self.summaries += 1
            if self.stop_at == self.summaries:
                self.stop_at = None
                self.controller.stop()
        return super().complete(system, context, turns, schema)


@pytest.fixture
def paying(controller, monkeypatch):
    """The app with Claude chosen for the summaries, and a file where all five proofs get one."""
    monkeypatch.setattr("prooflens.explain.OVERVIEW_MIN_STEPS", 1)
    monkeypatch.setattr(app_module, "ClaudeBackend", PaidModel)
    controller.settings.data["summaries"] = "claude"
    controller.summaries().controller = controller
    return controller


def summaries_of(controller, reader="mathematician"):
    """proof -> who wrote its summary."""
    return {tid: ((e.get("overview", {}).get("by") or {}).get(reader) or {}).get("name", "local")
            for tid, e in controller.result["theorems"].items() if isinstance(e.get("overview", {}).get(reader), list)}


def test_several_paid_summaries_are_asked_about_first_and_each_answer_holds(paying):
    c, claude = paying, paying.summaries()
    job = run(c)
    # The steps are all there, nothing was paid for, and the window has its question.
    assert job["state"] == "done" and len(readers_written(c)) == 5 and summaries_of(c) == {}
    assert claude.calls == 0 and c.budget.spent == 0
    assert job["question"] == {"summaries": 5, "proofs": 5, "cost": 0.35, "each": 0.07, "most": 0.28}
    with pytest.raises(ValueError, match="has changed"):
        c.answer("claude", 3)  # an answer to another question than the one that stands
    assert claude.calls == 0

    c.answer("none", 5)
    assert wait(c)["question"] is None and summaries_of(c) == {} and claude.calls == 0
    # A proof asked for by itself needs no question, also after "none".
    c.explain(["t2"])
    assert wait(c)["question"] is None and list(summaries_of(c)) == ["t2"] and claude.summaries == 1

    # Opened again, it asks again about the rest; the local model writes them free.
    assert run(c)["question"]["summaries"] == 4
    c.answer("local", 4)
    wait(c)
    assert sorted(summaries_of(c).values()) == [claude.name] + ["local"] * 4 and claude.summaries == 1
    assert run(c)["question"] is None  # nothing left to write

    # "Explain again" would replace all five. The old ones stand until there is an answer.
    assert run(c, force=True)["question"]["summaries"] == 5
    assert len(summaries_of(c)) == 5 and claude.summaries == 1
    c.answer("claude", 5)
    wait(c)
    assert set(summaries_of(c).values()) == {claude.name} and claude.summaries == 6
    assert c.budget.spent == pytest.approx(0.30)

    # Another reader, or all three of them: more than one again.
    c.set_reader("undergraduate")
    assert wait(c)["question"]["summaries"] == 5
    c.update_settings({"readers": "all"})
    assert wait(c)["question"]["summaries"] == 10 and claude.summaries == 6
    c.update_settings({"summaries": "local"})  # no longer a question
    assert wait(c)["question"] is None and claude.summaries == 6


def test_the_spending_limit_stops_summaries_midway_and_nothing_else(paying):
    c, claude = paying, paying.summaries()
    c.update_settings({"claudeLimit": 0.12})
    run(c)
    c.answer("claude", 5)
    job = wait(c)
    assert job["state"] == "done" and claude.summaries == 2 and c.budget.spent == pytest.approx(0.10)
    assert c.status()["limitHit"] and len(readers_written(c)) == 5 and len(summaries_of(c)) == 2
    said = [e["overview"]["failed"]["mathematician"] for e in page_data(c)["explanations"].values()
            if e["overview"].get("failed")]
    assert len(said) == 3 and "spending limit of $0.12" in said[0]
    # A higher limit takes up what there was no room for.
    c.update_settings({"claudeLimit": 5})
    assert wait(c)["state"] == "done" and len(summaries_of(c)) == 5 and not c.status()["limitHit"]
    # At the limit, writing anew leaves the older summaries where they are.
    c.update_settings({"claudeLimit": 0.26})
    run(c, force=True)
    c.answer("claude", 5)
    wait(c)
    assert claude.summaries == 5 and len(summaries_of(c)) == 5 and c.status()["limitHit"]
    for wrong in (0, -1, 1000, "1", True, float("nan")):
        with pytest.raises(ValueError, match="spending limit"):
            c.update_settings({"claudeLimit": wrong})
    assert c.budget.limit == 0.26


def test_a_batch_cancelled_midway_goes_on_when_asked_and_a_restart_asks_again(paying):
    c, claude = paying, paying.summaries()
    run(c)
    claude.stop_at = 2
    c.answer("claude", 5)
    assert wait(c)["state"] == "stopped"
    # The second was under way: it is paid for, but not whole, and is written again later.
    assert claude.summaries == 2 and len(summaries_of(c)) == 1 and c.budget.spent == pytest.approx(0.10)

    c._let_go()  # the app closed and opened: the choice and the limit are kept, the count is not
    again = Controller(c.data_dir)
    again.backend = lambda: c.model
    assert again.budget.spent == 0 and again.settings.data["summaries"] == "claude"
    assert run(again)["question"]["summaries"] == 4 and again.budget.spent == 0
    again._let_go()

    c.explain([])  # "Continue", had it not been closed
    assert wait(c)["state"] == "done" and len(summaries_of(c)) == 5 and claude.summaries == 6


def test_a_summary_agreed_to_is_written_where_the_steps_failed_meanwhile(paying, monkeypatch):
    from prooflens import explain as explain_module

    c, claude, real = paying, paying.summaries(), explain_module.explain_subproof

    def cannot(backend, thm, *rest, **more):
        if thm.name == "and_swap":
            raise AnswerError("the answer was cut off")
        return real(backend, thm, *rest, **more)

    monkeypatch.setattr(explain_module, "explain_subproof", cannot)
    job = run(c)
    assert job["question"]["summaries"] == 5 and c.gave_up == {("t1", "mathematician")}
    c.update_settings({"claudeLimit": 2})  # asked once more, about the same five
    assert wait(c)["question"]["summaries"] == 5 and claude.calls == 0
    c.answer("claude", 5)
    assert wait(c)["state"] == "done" and len(summaries_of(c)) == 5 and claude.summaries == 5


def test_the_question_is_answered_through_the_page(server, paying):
    base, token = server
    run(paying)
    status = call(base + "/api/status", token)[1]
    assert status["job"]["question"]["summaries"] == 5 and status["spent"] == 0 and status["limitHit"] is False
    assert call(base + "/api/summaries", None, {"choice": "claude", "count": 5})[0] == 403
    assert call(base + "/api/summaries", token, {"choice": "claude"})[0] == 400
    assert call(base + "/api/summaries", token, {"choice": "all", "count": 5})[0] == 400
    assert paying.summaries().calls == 0
    assert call(base + "/api/summaries", token, {"choice": "claude", "count": 5})[0] == 200
    wait(paying)
    assert len(summaries_of(paying)) == 5


def test_writing_goes_on_by_itself_once_ollama_is_started_from_the_window(controller, monkeypatch):
    model, down = controller.model, [True]

    def prepare():
        if down[0]:
            raise NotReady("could not reach Ollama at http://127.0.0.1:11434.")

    monkeypatch.setattr(model, "prepare", prepare)
    monkeypatch.setattr(model, "has_model", lambda installed: not down[0])
    job = run(controller)
    assert job["state"] == "error" and job["waitsFor"] and readers_written(controller) == {}
    # Started, but the model is not there yet: nothing is tried again.
    monkeypatch.setattr(app_module.firstrun, "start_ollama", lambda report, shared: None)
    controller.set_up("ollama")
    settled(controller)
    assert controller.status()["job"]["state"] == "error"
    monkeypatch.setattr(app_module.firstrun, "download_model", lambda *a: down.clear() or down.append(False))
    controller.set_up("model")
    settled(controller)
    job = wait(controller)
    assert job["state"] == "done" and not job["waitsFor"] and len(readers_written(controller)) == 5
    # Another kind of failure is not taken up again by itself.
    down[0] = False
    monkeypatch.setattr(model, "prepare", lambda: (_ for _ in ()).throw(BackendError("broken")))
    job = run(controller, force=True)
    assert job["state"] == "error" and not job["waitsFor"]


def settled(controller):
    for _ in range(200):
        if controller.status()["setup"]["state"] != "running":
            time.sleep(0.05)
            return
        time.sleep(0.02)
    raise AssertionError("setting up did not end")


def test_the_window_is_told_whether_the_model_is_loaded(controller):
    class Loading(FakeModel):
        loaded = False

        def in_memory(self, timeout=10):
            if self.loaded is None:
                raise BackendError("an old Ollama that cannot say")
            return self.loaded

    controller.model = Loading()
    seen = []
    for controller.model.loaded in (False, True, None):
        seen.append(controller.checks(fresh=True)["modelLoaded"])
    assert seen == [False, True, True]


def test_an_example_is_called_by_its_line(controller):
    run(controller)
    controller.doc.theorems[1].name = "example"
    label = f"example, line {controller.doc.theorems[1].start[0]}"
    assert controller.doc.theorems[1].label == label and controller.doc.theorems[0].label == controller.doc.theorems[0].name
    controller._show()
    assert [t["label"] for t in page_data(controller)["theorems"]][:2] == [controller.doc.theorems[0].name, label]
    controller.now = ("t1", "mathematician")
    controller._progress()
    assert label in controller.job["message"]


def test_the_toolbar_counts_what_is_not_proved(controller, monkeypatch, tmp_path):
    source = tmp_path / "Rests.lean"
    source.write_bytes((ROOT / "tests/fixtures/Rests.lean").read_bytes())
    trace = json.loads((ROOT / "tests/fixtures/Rests.trace.json").read_text(encoding="utf-8"))
    monkeypatch.setattr(app_module, "check", lambda file, *a, **k: (trace, file.read_text(encoding="utf-8")))
    controller.start(str(source))
    summary = wait(controller)["summary"]
    doc = controller.doc
    marked = [t.name for t in doc.theorems if t.status in ("error", "incomplete") or any(
        r["kind"] == "unproved" for r in t.rests)]
    assert summary["unproved"] == len(marked) == 8
    assert summary["proofs"] - summary["skipped"] == controller.status()["job"]["proofs"]["all"]
