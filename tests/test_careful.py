"""The careful check: the model reasons about finished sentences, one at a time, when asked to."""
import json
import time

import pytest
from test_app import SAMPLE, call, controller, page_data, run, server, wait  # noqa: F401 (fixtures)

from prooflens import safely
from prooflens.backends import AnswerError, BackendError
from prooflens.explain import CAREFUL_SCHEMA, CAREFUL_SYSTEM, careful_left

READER = "mathematician"


class Reasoner:
    """Turns down, or fails on, the sentences it is told to (counted from 1)."""

    def __init__(self, wrong=(), silent=(), breaks=0, then=lambda n: None):
        self.wrong, self.silent, self.breaks, self.then, self.asked = wrong, silent, breaks, then, []

    def complete(self, system, context, turns, schema):
        assert system == CAREFUL_SYSTEM and schema is CAREFUL_SCHEMA
        self.asked.append(turns[0]["content"])
        n = len(self.asked)
        self.then(n)
        if n == self.breaks:
            raise BackendError("Ollama broke off in the middle of an answer. Try again.")
        if n in self.silent:
            raise AnswerError("the answer was cut off")
        return {"record": "", "sentence": "", "differences": ["It claims too much."] if n in self.wrong else [], "same": n not in self.wrong}


def longest(c):
    """The proof with the most sentences, and how many they are."""
    entries = c.result["theorems"]
    tid = max(entries, key=lambda t: careful_left(entries[t], READER))
    return tid, careful_left(entries[tid], READER)


def items(c, tid):
    return [i for part in page_data(c)["explanations"][tid]["subproofs"].values() for i in part[READER]]


def check(c, tid, reasoner):
    c.reasoning_backend = lambda: reasoner
    c.check_carefully(tid, READER)
    return wait(c)


def test_a_sentence_turned_down_gives_way_to_lean_s_line(controller):  # noqa: F811
    run(controller)
    tid, n = longest(controller)
    before, others = items(controller, tid), {t: e for t, e in page_data(controller)["explanations"].items() if t != tid}
    assert n >= 3 and not any("careful" in i for i in before)  # off until it is asked for
    model = Reasoner(wrong=[2], silent=[3])
    job = check(controller, tid, model)
    assert job["state"] == "done" and len(model.asked) == n
    assert "THE RECORD:" in model.asked[0] and "SENTENCE:\nIt remains to check this." in model.asked[0]
    told = job["careful"]
    assert (told["checked"], told["turnedDown"], told["noAnswer"], told["left"], told["error"]) == (n, 1, 1, 0, None)
    after = items(controller, tid)
    assert [i["lines"] for i in after] == [i["lines"] for i in before]  # every line is still there, in its place
    # What fixed code says is not the model's, and the model is not asked about it.
    assert any(i.get("fixed") for i in before) and not any("careful" in i for i in after if i.get("fixed"))
    sentences = [k for k, i in enumerate(before) if not i.get("exact") and not i.get("fixed")]
    gone = after[sentences[1]]
    assert gone["exact"] and gone["text"] != "It remains to check this."
    assert after[sentences[0]]["careful"] == "passed" and after[sentences[2]]["careful"] == "no answer"
    entry = page_data(controller)["explanations"][tid]
    assert [f["problem"] for f in entry["findings"] if f["source"] == "careful"] == ["It claims too much."]
    assert {t: e for t, e in page_data(controller)["explanations"].items() if t != tid} == others
    # Nothing is left to check, also after the file is opened again.
    run(controller)
    assert items(controller, tid) == after
    with pytest.raises(ValueError, match="no sentence"):
        controller.check_carefully(tid, READER)


@pytest.mark.parametrize("end", ["checked", "written", "stopped", "failed"])
def test_the_last_page_is_there_before_the_work_is_said_to_be_over(controller, monkeypatch, end):  # noqa: F811
    """Else an export at that moment holds a sentence the check has just turned down."""
    from prooflens import app as app_module
    if end == "checked":
        run(controller)
        tid, _ = longest(controller)
    real = app_module.render

    def slowly(*args, **more):
        time.sleep(0.15)
        return real(*args, **more)

    monkeypatch.setattr(app_module, "render", slowly)
    if end == "checked":
        controller.reasoning_backend = lambda: Reasoner(wrong=[1, 2, 3])
        controller.check_carefully(tid, READER)
    else:
        whole = type(controller.model).complete
        calls = []

        def complete(self, *asked):
            calls.append(1)
            if len(calls) == 3 and end == "stopped":
                controller.stop()
            if len(calls) == 3 and end == "failed":
                raise app_module.BackendError("could not reach Ollama")
            return whole(self, *asked)

        monkeypatch.setattr(type(controller.model), "complete", complete)
        controller.start(str(SAMPLE))
    limit = time.monotonic() + 60
    while controller.job["state"] == "running" and time.monotonic() < limit:
        time.sleep(0.002)
    at_once = (controller.job["version"], page_data(controller), json.dumps(controller.result, sort_keys=True))
    time.sleep(0.6)
    assert (controller.job["version"], page_data(controller), json.dumps(controller.result, sort_keys=True)) == at_once
    assert '"pending": false' in safely.read_bytes(controller.page).decode("utf-8")


def test_the_window_is_not_left_waiting_when_the_last_page_cannot_be_drawn(controller):  # noqa: F811
    run(controller)
    tid, _ = longest(controller)
    controller._stop.clear()
    controller.reasoning_backend = Reasoner
    controller.job.update(state="running")
    controller.careful = (tid, READER)
    controller._show = lambda over=False: (_ for _ in ()).throw(OSError("disk full")) if over else None
    controller._check("done", "t", 1)
    assert controller.job["state"] == "done"


def test_a_check_that_is_cancelled_keeps_what_it_did_and_goes_on_from_there(controller):  # noqa: F811
    run(controller)
    tid, n = longest(controller)
    job = check(controller, tid, Reasoner(wrong=[1], then=lambda k: k == 2 and controller.stop()))
    assert job["state"] == "done"  # not "stopped": no writing is waiting to be gone on with
    assert job["careful"]["checked"] == 2 and job["careful"]["left"] == n - 2 and job["careful"]["turnedDown"] == 1
    saved = json.loads((controller.out / "explanations.json").read_text(encoding="utf-8"))
    assert careful_left(saved["theorems"][tid], READER) == n - 2
    rest = Reasoner()
    job = check(controller, tid, rest)
    assert len(rest.asked) == n - 2 and job["careful"]["left"] == 0


def test_a_check_that_breaks_off_says_so_and_keeps_the_page(controller):  # noqa: F811
    run(controller)
    tid, n = longest(controller)
    job = check(controller, tid, Reasoner(breaks=2))
    assert job["state"] == "done" and "broke off" in job["careful"]["error"] and job["careful"]["checked"] == 1
    assert len([i for i in items(controller, tid) if not i.get("exact") and not i.get("fixed")]) == n


def test_writing_anew_asks_for_a_new_check(controller):  # noqa: F811
    run(controller)
    tid, n = longest(controller)
    check(controller, tid, Reasoner())
    controller.explain([tid], again=True)
    job = wait(controller)
    assert job["careful"] is None and careful_left(controller.result["theorems"][tid], READER) == n


def test_a_proof_asked_for_meanwhile_is_written_after_the_check(controller):  # noqa: F811
    run(controller)
    tid, _ = longest(controller)

    def look_elsewhere(k):
        if k == 1:
            controller.explain([tid], reader="undergraduate")
            assert controller.job["state"] == "running"
            assert page_data(controller)["app"] == {"waiting": {}, "now": None, "careful": [tid, READER]}
    check(controller, tid, Reasoner(then=look_elsewhere))
    for _ in range(100):  # the writing begins by itself once the check has ended
        wait(controller)
        if "undergraduate" in next(iter(controller.result["theorems"][tid]["subproofs"].values())):
            break
    else:
        raise AssertionError("the reading asked for was not written")


def test_the_window_is_told_how_long_it_takes_and_what_it_is_worth(server, controller):  # noqa: F811
    base, token = server
    assert call(base + "/api/status", token=token)[1]["carefulSeconds"] > 5
    status, said = call(base + "/api/careful", token=token, body={"id": "t0", "reader": READER})
    assert status == 400 and "at work" in said["error"]
    run(controller)
    assert call(base + "/api/careful", token=token, body={"id": "nope", "reader": READER})[0] == 400
    assert call(base + "/api/careful", body={"id": "t0", "reader": READER})[0] == 403
    import urllib.request
    shell = urllib.request.urlopen(base + "/").read().decode()
    assert "__CAREFUL__" not in shell and "wrong sentences and" in shell
