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

    def fake_extract(lean_file, trace_path, env=None, should_stop=None, reuse=False):
        trace_path.parent.mkdir(parents=True, exist_ok=True)
        return trace

    monkeypatch.setattr(app_module, "extract", fake_extract)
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
                                controller.page.read_text(encoding="utf-8"), re.S).group(1))


def readers_written(controller):
    """For each proof, the readers every part of it has sentences for."""
    return {tid: sorted({a for part in entry["subproofs"].values() for a in READERS if a in part})
            for tid, entry in page_data(controller)["explanations"].items()}


READERS = ("mathematician", "lean_learner", "undergraduate")


def test_opening_a_file_explains_every_proof(controller):
    job = run(controller)
    assert job["state"] == "done", job["error"]
    assert job["summary"] == {"proofs": 5, "explained": 5, "flagged": 0, "skipped": 0}
    assert job["done"] == job["total"] == 6  # the parts of the five proofs, for the one reader in view
    assert job["proofs"] == {"all": 5, "wanted": 5, "allSeconds": 0}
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
    assert job["state"] == "done" and job["done"] == 6
    # The 5 lines of and_swap (its goal and four steps), each shown exactly; the other
    # proofs are untouched.
    assert job["summary"] == {"proofs": 5, "explained": 5, "flagged": 5, "skipped": 0}
    data = json.loads(re.search(
        r'<script id="data" type="application/json">(.*?)</script>',
        controller.page.read_text(encoding="utf-8"), re.S).group(1))
    assert data["failed"] == {}
    swap = data["explanations"]["t1"]
    assert all(it["exact"] for it in swap["subproofs"]["t1"]["mathematician"])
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
    monkeypatch.setattr(app_module, "extract", lambda lean_file, trace_path, env=None, should_stop=None, reuse=False: trace)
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
    assert controller.model.calls == 3 * first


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
    assert data["explanations"] == {} and data["app"] == {"waiting": {}, "now": None}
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

        def fails(report):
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
