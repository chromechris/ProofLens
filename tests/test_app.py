"""Checks the app's job runner and local server, with Lean and the model replaced by stand-ins."""
import json
import re
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

import pytest

from prooflens import app as app_module
from prooflens.app import Controller, make_server
from prooflens.backends import AnswerError, BackendError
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

    def fake_extract(lean_file, trace_path, env=None):
        trace_path.parent.mkdir(parents=True, exist_ok=True)
        return trace

    monkeypatch.setattr(app_module, "extract", fake_extract)
    monkeypatch.setattr(app_module, "extractor_is_built", lambda toolchain=None: True)
    monkeypatch.setattr(app_module, "find_lake", lambda: "lake")
    c = Controller(tmp_path)
    c.model = FakeModel()
    c.backend = lambda: c.model
    return c


def run(controller, force=False):
    controller.start(str(SAMPLE), force=force)
    deadline = time.monotonic() + 20
    while controller.job["state"] == "running":
        assert time.monotonic() < deadline, "the job did not finish"
        time.sleep(0.02)
    return controller.job


def test_opening_a_file_explains_every_proof(controller):
    job = run(controller)
    assert job["state"] == "done", job["error"]
    assert job["summary"] == {"proofs": 5, "explained": 5, "flagged": 0, "skipped": 0}
    assert job["done"] == job["total"] == 5
    page = controller.page.read_text(encoding="utf-8")
    assert "A fake title" in page and "/vendor/katex/katex.min.js" in page
    assert '"pending": false' in page
    assert controller.settings.data["recent"] == [str(SAMPLE)]


def test_second_open_reuses_saved_explanations_without_the_model(controller):
    run(controller)
    controller.model = FakeModel(fail=True)  # as if Ollama were not running
    job = run(controller)
    assert job["state"] == "done" and controller.model.calls == 0
    assert "A fake title" in controller.page.read_text(encoding="utf-8")


def test_model_failure_still_shows_what_lean_produced(controller):
    controller.model = FakeModel(fail=True)
    job = run(controller)
    assert job["state"] == "error" and "could not reach Ollama" in job["error"]
    page = controller.page.read_text(encoding="utf-8")
    assert "zero_add" in page and '"pending": false' in page


def test_proof_the_model_cannot_finish_is_shown_in_exact_lines(controller):
    controller.model = FakeModel(cut_off="and_swap")
    job = run(controller)
    assert job["state"] == "done" and job["done"] == 5
    # 3 readers x 5 lines of and_swap (its goal and four steps), each shown exactly; the
    # other proofs are untouched.
    assert job["summary"] == {"proofs": 5, "explained": 5, "flagged": 15, "skipped": 0}
    data = json.loads(re.search(
        r'<script id="data" type="application/json">(.*?)</script>',
        controller.page.read_text(encoding="utf-8"), re.S).group(1))
    assert data["failed"] == {}
    swap = data["explanations"]["t1"]
    assert all(it["exact"] for aud in ("mathematician", "lean_learner", "undergraduate")
               for it in swap["subproofs"]["t1"][aud])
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
    monkeypatch.setattr(app_module, "extract", lambda lean_file, trace_path, env=None: trace)
    controller.model = FakeModel(fail=True)
    run(controller)
    data = json.loads(re.search(
        r'<script id="data" type="application/json">(.*?)</script>',
        controller.page.read_text(encoding="utf-8"), re.S).group(1))
    assert "t0" not in data["explanations"]  # changed proof: old prose dropped
    assert set(data["explanations"]) == {"t1", "t2", "t3", "t4"}  # unchanged ones kept


def test_file_needing_mathlib_offers_the_download_then_reopens(controller, tmp_path, monkeypatch):
    from prooflens.extract import LeanEnv, MathlibNeeded

    downloaded = []

    def fake_resolve(file):
        if not downloaded:
            raise MathlibNeeded("This file imports Mathlib.")
        return LeanEnv("mathlib", tmp_path, "leanprover/lean4:v4.36.0")

    def fake_setup(report):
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
