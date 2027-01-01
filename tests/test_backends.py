"""Checks the Claude backend and the writer-plus-checker pairing. No request leaves the
machine: the Claude API is replaced by a stand-in, so no key is needed."""
import json
import types
from pathlib import Path

import pytest

from prooflens.backends import (PLAIN_TEXT, AnswerError, BackendError, ClaudeBackend, OllamaBackend,
                                WithChecker, make_backend, repeats_itself, whole_backslashes)
from prooflens.explain import ANSWER_SCHEMA, REVIEW_SCHEMA, explain_subproof
from prooflens.model import build_document

ROOT = Path(__file__).resolve().parent.parent


def test_request_puts_what_repeats_first_and_marks_it_for_caching():
    backend = ClaudeBackend()
    request = backend._request("INSTRUCTIONS", "THE PART", [{"role": "user", "content": "Restate it."}], ANSWER_SCHEMA)
    assert request["model"] == "claude-opus-5-5"
    assert request["system"] == [{"type": "text", "text": "INSTRUCTIONS", "cache_control": {"type": "ephemeral"}}]
    assert request["messages"] == [{"role": "user", "content": [
        {"type": "text", "text": "THE PART", "cache_control": {"type": "ephemeral"}},
        {"type": "text", "text": "Restate it."}]}]
    assert request["output_config"] == {"effort": "high", "format": {"type": "json_schema", "schema": ANSWER_SCHEMA}}
    assert "thinking" not in request and "temperature" not in request  # neither is accepted by this model


def test_request_without_a_part_sends_no_empty_block():
    # The check of one sentence has no part of the proof to send; an empty text block is refused.
    request = ClaudeBackend()._request("CHECK", "", [{"role": "user", "content": "The sentence."}], REVIEW_SCHEMA)
    assert request["messages"] == [{"role": "user", "content": "The sentence."}]
    # Later turns (the model's answer, then what was wrong with it) go as they are.
    turns = [{"role": "user", "content": "a"}, {"role": "assistant", "content": "{}"}, {"role": "user", "content": "b"}]
    again = ClaudeBackend()._request("S", "PART", turns, ANSWER_SCHEMA)["messages"]
    assert [m["role"] for m in again] == ["user", "assistant", "user"] and again[2]["content"] == "b"


def test_effort_can_be_set_and_is_left_out_where_the_model_has_none(monkeypatch):
    monkeypatch.setenv("PROOFLENS_CLAUDE_EFFORT", "medium")
    assert ClaudeBackend()._request("s", "", [{"role": "user", "content": "x"}], {})["output_config"]["effort"] == "medium"
    assert ClaudeBackend().cache_key == "claude/claude-opus-5-5/effort=medium"  # another effort, other explanations
    old = ClaudeBackend("claude-haiku-4-5")._request("s", "", [{"role": "user", "content": "x"}], {})
    assert "effort" not in old["output_config"]


class FakeApi:
    """Stands in for the SDK's client: records each request and answers as told."""

    def __init__(self, text='{"title": "t", "items": []}', stop_reason="end_turn"):
        self.calls = []
        reply = types.SimpleNamespace(
            stop_reason=stop_reason,
            content=[types.SimpleNamespace(type="thinking", thinking=""),
                     types.SimpleNamespace(type="text", text=text)],
            usage=types.SimpleNamespace(input_tokens=100, cache_read_input_tokens=900,
                                        cache_creation_input_tokens=None, output_tokens=50))

        class Stream:
            def __enter__(inner):
                return inner

            def __exit__(inner, *exc):
                return False

            def get_final_message(inner):
                return reply

        def stream(path):
            def call(**kwargs):
                self.calls.append((path, kwargs))
                return Stream()
            return types.SimpleNamespace(stream=call)

        self.messages = stream("plain")
        self.beta = types.SimpleNamespace(messages=stream("beta"))


def ask(backend, **kwargs):
    backend._client = FakeApi(**kwargs)
    return backend.complete("S", "PART", [{"role": "user", "content": "x"}], ANSWER_SCHEMA)


def test_answer_is_read_from_the_text_block_and_the_use_is_counted():
    pytest.importorskip("anthropic")
    backend = ClaudeBackend()
    assert ask(backend) == {"title": "t", "items": []}
    path, sent = backend._client.calls[0]
    # This model can decline a request; the API is asked to retry on its fallback model then.
    assert path == "beta" and sent["fallbacks"] == "default" and sent["betas"] == ["server-side-fallback-2026-07-01"]
    assert backend.usage == {"requests": 1, "input": 100, "cache_read": 900, "cache_write": 0, "output": 50}
    note = backend.cost_note()
    assert "1 requests, 1,000 tokens in (900 of them read from cache), 50 tokens out" in note
    assert note.endswith("about $0.00 at list prices")


def test_model_without_a_fallback_is_not_asked_for_one():
    pytest.importorskip("anthropic")
    backend = ClaudeBackend("claude-haiku-5-5")
    ask(backend)
    path, sent = backend._client.calls[0]
    assert path == "plain" and "fallbacks" not in sent and "betas" not in sent
    assert "list prices" not in backend.cost_note()  # no price on record for this model: tokens only


def test_unusable_answers_concern_one_request_only():
    pytest.importorskip("anthropic")
    for kwargs, said in (({"stop_reason": "refusal"}, "declined"), ({"stop_reason": "max_tokens"}, "cut off"),
                         ({"text": "not json"}, "not valid JSON")):
        with pytest.raises(AnswerError, match=said):
            ask(ClaudeBackend(), **kwargs)


def test_missing_key_is_said_before_any_request(monkeypatch):
    pytest.importorskip("anthropic")
    for name in ("ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("ANTHROPIC_CONFIG_DIR", str(ROOT / "tests" / "no-such-profile"))  # no saved sign-in either
    with pytest.raises(BackendError, match="Set the environment variable ANTHROPIC_API_KEY"):
        ClaudeBackend().prepare()


def test_a_second_model_can_be_named_to_check_the_sentences(monkeypatch):
    for name in ("PROOFLENS_BACKEND", "PROOFLENS_MODEL", "PROOFLENS_CHECKER"):
        monkeypatch.delenv(name, raising=False)
    plain = make_backend()
    assert isinstance(plain, OllamaBackend)
    paired = make_backend(checker="claude:claude-sonnet-5-5")
    assert isinstance(paired, WithChecker) and isinstance(paired.checker, ClaudeBackend)
    assert paired.checker.model == "claude-sonnet-5-5" and paired.model == plain.model
    assert paired.name == "gemma4:12b (local, via Ollama), checked by claude-sonnet-5-5 (Claude API)"
    # Explanations checked by another model are not the ones saved without it.
    assert paired.cache_key != plain.cache_key and "claude-sonnet-5-5" in paired.cache_key
    monkeypatch.setenv("PROOFLENS_CHECKER", "claude")
    assert make_backend().checker.model == "claude-opus-5-5"
    with pytest.raises(BackendError, match="unknown backend"):
        make_backend(checker="gpt")


def test_a_model_for_the_summaries_alone_can_be_named(monkeypatch):
    from prooflens.backends import make_summaries

    monkeypatch.delenv("PROOFLENS_SUMMARIES", raising=False)
    assert make_summaries() is None  # nothing is sent anywhere unless it is asked for
    assert make_summaries("claude").model == "claude-opus-5-5"
    assert make_summaries("claude:claude-sonnet-5-5").model == "claude-sonnet-5-5"
    monkeypatch.setenv("PROOFLENS_SUMMARIES", "claude")
    paid = make_summaries()
    assert isinstance(paid, ClaudeBackend) and paid.cost() == 0
    paid.usage.update(requests=1, input=1_000_000)
    assert paid.cost() == 4.0 and ClaudeBackend("unknown").cost() is None


class Scripted:
    """A model that counts what it is asked, by kind of request."""

    def __init__(self, name):
        self.name, self.cache_key = name, name
        self.writes = self.checks = 0

    def prepare(self):
        pass

    def complete(self, system, context, turns, schema):
        if schema is REVIEW_SCHEMA:
            self.checks += 1
            return {"says": "", "check": "", "verdict": "supported", "problem": ""}
        self.writes += 1
        return {"title": "Swap", "items": [
            {"lines": [1, 2], "text": "Assume $p \\\\land q$; we must show $q \\\\land p$."},
            {"lines": [3], "text": "It suffices to prove $q$ and $p$ separately."},
            {"lines": [4, 5], "text": "Both are parts of the assumption."}]}


def test_writer_writes_and_checker_checks():
    trace = json.loads((ROOT / "tests/fixtures/Basics.trace.json").read_text(encoding="utf-8"))
    doc = build_document(trace, (ROOT / "examples/Basics.lean").read_text(encoding="utf-8"))
    thm = doc.theorems[1]  # and_swap
    writer, checker = Scripted("writer"), Scripted("checker")
    answer, findings = explain_subproof(WithChecker(writer, checker), thm, thm.root, "lean_learner", doc.consts)
    assert findings == [] and [it.get("fixed", False) for it in answer["items"]] == [True, False, False, False]
    assert (writer.writes, writer.checks) == (1, 0)  # the writer is never asked to check
    assert (checker.writes, checker.checks) == (0, 3)  # one check per sentence, by the checker
    # Without a checker one model does both.
    alone = Scripted("alone")
    explain_subproof(alone, thm, thm.root, "lean_learner", doc.consts)
    assert (alone.writes, alone.checks) == (1, 3)


def test_a_local_model_stuck_repeating_itself_is_asked_again_then_given_up_on():
    class Stuck(OllamaBackend):
        def __init__(self, good_after):
            super().__init__("some-model")
            self._think, self.sent, self.good_after = False, [], good_after

        def _answer(self, payload, timeout=900):
            self.sent.append(dict(payload["options"]))
            if len(self.sent) <= self.good_after:
                raise BackendError("Ollama returned an error: prediction aborted, token repeat limit reached")
            return {"message": {"content": '{"ok": true}'}, "done_reason": "stop"}

    once = Stuck(good_after=1)
    assert once.complete("s", "c", [{"role": "user", "content": "q"}], {}) == {"ok": True}
    assert once.sent[0]["temperature"] == 0 and once.sent[1]["repeat_penalty"] > 1  # the second try differs
    always = Stuck(good_after=9)
    with pytest.raises(AnswerError, match="cut off"):  # one answer lost, not the whole run
        always.complete("s", "c", [{"role": "user", "content": "q"}], {})
    assert len(always.sent) == 3

    class Down(OllamaBackend):
        def _answer(self, payload, timeout=900):
            raise BackendError("could not reach Ollama at http://localhost:11434.")
    down = Down("some-model")
    down._think = False
    with pytest.raises(BackendError, match="could not reach") as caught:
        down.complete("s", "c", [{"role": "user", "content": "q"}], {})
    assert not isinstance(caught.value, AnswerError)


def test_a_text_can_only_hold_doubled_backslashes():
    import re

    ok = lambda raw: re.match(PLAIN_TEXT, raw) is not None  # noqa: E731
    assert ok(r"$a \\le b$ and \"so\"") and ok(r"a \\\\ b") and ok("∀ x, plain")
    for raw in (r"$2 \textstyle$", r"$x \notin A$", "a line\nbreak", 'a "quote', r"$x \\\\\\in A$",
                r"$j \\\\/ s$", r"$j \\\\,// s$", r"$j \\/ s$"):  # what it wrote for `\in` when it might
        assert not ok(raw), raw
    held = whole_backslashes(ANSWER_SCHEMA)
    assert held["properties"]["items"]["items"]["properties"]["text"]["pattern"] == PLAIN_TEXT
    assert "pattern" not in ANSWER_SCHEMA["properties"]["title"]  # the original is left as it was
    verdict = whole_backslashes(REVIEW_SCHEMA)["properties"]["verdict"]
    assert "pattern" not in verdict and verdict["enum"]


def test_endless_repetition_is_recognised_and_ordinary_text_is_not():
    assert repeats_itself("We show that $2 " + r"\textstyle" * 40)
    assert repeats_itself('{"title": "x",' + " " * 300)
    assert not repeats_itself("The sum is $1 + 1 + 1 + 1 + 1 + 1$. " * 2)
    assert not repeats_itself(r"$\begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$" * 2)


def test_an_answer_is_read_as_it_is_written_and_cut_when_it_repeats(monkeypatch):
    import json
    import threading
    from http.server import BaseHTTPRequestHandler, HTTPServer

    asked = []

    class Server(BaseHTTPRequestHandler):
        def do_POST(self):
            asked.append(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
            self.send_response(200)
            self.end_headers()
            try:
                if len(asked) == 1:
                    for _ in range(100000):
                        self.wfile.write(b'{"message": {"content": "over and "}}\n')
                else:
                    self.wfile.write(b'{"message": {"content": "{\\"ok\\": "}}\n{"message": {"content": "true}"}}\n'
                                     b'{"message": {"content": ""}, "done": true, "done_reason": "stop"}\n')
            except OSError:
                pass  # the reader hung up, as it should

        def log_message(self, *args):
            pass

    server = HTTPServer(("127.0.0.1", 0), Server)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    monkeypatch.setenv("OLLAMA_HOST", f"127.0.0.1:{server.server_address[1]}")
    backend = OllamaBackend("m")
    backend._think = False
    assert backend.complete("s", "c", [{"role": "user", "content": "q"}], ANSWER_SCHEMA) == {"ok": True}
    server.shutdown()
    first, second = (a["options"] for a in asked)
    assert second["num_ctx"] == first["num_ctx"]  # no larger window for a loop: the model stays loaded
    assert asked[0]["stream"] is True and "pattern" in asked[0]["format"]["properties"]["title"]


def test_a_spending_limit_holds_back_the_most_a_request_can_cost():
    pytest.importorskip("anthropic")
    from prooflens.backends import Budget, SpendingLimit

    budget = Budget(0.30)
    backend = ClaudeBackend(budget=budget, max_tokens=6000)  # 6,000 tokens out are 12 cents
    ask(backend)
    assert budget.held == pytest.approx(0) and budget.spent == pytest.approx(backend.cost()) and 0 < budget.spent < 0.01
    budget.hold(0.17)  # another request under way counts as if it cost the most it can
    api = FakeApi()
    backend._client = api
    with pytest.raises(SpendingLimit, match="limit of \\$0.30"):
        backend.complete("S", "PART", [{"role": "user", "content": "x"}], ANSWER_SCHEMA)
    assert api.calls == [] and budget.hit and budget.held == pytest.approx(0.17)
    budget.settle(0.17, 0.0)
    ask(backend)
    # Without a price on record no limit can be kept; without a limit it does not matter.
    with pytest.raises(BackendError, match="no price is known"):
        ask(ClaudeBackend("claude-haiku-5-5", budget=Budget(1.0)))
    ask(ClaudeBackend("claude-haiku-5-5"))


def test_a_request_that_breaks_off_counts_and_one_that_is_turned_down_does_not(monkeypatch):
    anthropic = pytest.importorskip("anthropic")
    from prooflens import backends

    monkeypatch.setattr(backends.time, "sleep", lambda s: None)

    class Broken(FakeApi):
        """Fails as told, before the answer begins or in the middle of it; then answers."""

        def __init__(self, *failures):
            super().__init__()
            good = self.beta.messages.stream

            def stream(**kwargs):
                if not failures_left:
                    return good(**kwargs)
                self.calls.append(kwargs)
                error, opened = failures_left.pop(0)
                if not opened:
                    raise error

                class Breaks:
                    __enter__ = lambda s: s
                    __exit__ = lambda s, *exc: False

                    def get_final_message(s):
                        raise error
                return Breaks()

            failures_left = list(failures)
            self.beta = types.SimpleNamespace(messages=types.SimpleNamespace(stream=stream))

    def status(code, kind):
        error = kind.__new__(kind)
        Exception.__init__(error, "no")
        error.status_code, error.message = code, "no"
        return error

    def tried(*failures):
        backend = ClaudeBackend(budget=backends.Budget(5.0), max_tokens=6000)
        backend._client = Broken(*failures)
        try:
            backend.complete("S", "PART", [{"role": "user", "content": "x"}], ANSWER_SCHEMA)
            failed = None
        except BackendError as e:
            failed = str(e)
        assert backend.budget.held == pytest.approx(0) and backend.budget.spent == pytest.approx(backend.cost())
        return failed, len(backend._client.calls), backend.unconfirmed

    busy = status(529, anthropic.APIStatusError)
    assert tried((busy, False)) == (None, 2, 0)  # busy: asked again, and only the answer costs
    assert tried(*[(busy, False)] * 3)[1:] == (3, 0)
    failed, calls, unconfirmed = tried((status(401, anthropic.AuthenticationError), False))
    assert "rejected the key" in failed and (calls, unconfirmed) == (1, 0)
    # In the middle of an answer nobody says what it cost: the most is counted, and it is not repeated.
    failed, calls, unconfirmed = tried((OSError("gone"), True))
    assert "broke off" in failed and calls == 1 and 0.12 < unconfirmed < 0.15


def test_the_command_line_takes_a_limit_for_all_that_a_run_pays_for(monkeypatch, tmp_path):
    from prooflens import __main__ as cli

    seen = {}
    monkeypatch.setattr(cli, "_load_doc", lambda file: None)
    monkeypatch.setattr(cli, "explain_document", lambda doc, out, backend, summaries=None, **k: seen.update(
        backend=backend, summaries=summaries))
    for name in ("PROOFLENS_SUMMARIES", "PROOFLENS_CHECKER", "PROOFLENS_BACKEND", "PROOFLENS_SPENDING_LIMIT"):
        monkeypatch.delenv(name, raising=False)
    run = lambda *args: cli.main(["explain", str(tmp_path / "x.lean"), *args])

    assert run("--summaries", "claude") == 0 and seen["summaries"].budget.limit == 1.0
    assert run("--summaries", "claude", "--spending-limit", "none") == 0 and seen["summaries"].budget.limit is None
    assert run("--summaries", "claude", "--checker", "claude", "--spending-limit", "$2.50") == 0
    assert seen["summaries"].budget is seen["backend"].checker.budget and seen["summaries"].budget.limit == 2.5
    assert run("--checker", "claude") == 0 and seen["backend"].checker.budget.limit is None  # as before
    monkeypatch.setenv("PROOFLENS_SPENDING_LIMIT", "0.5")
    assert run("--backend", "claude") == 0 and seen["backend"].budget.limit == 0.5
    monkeypatch.setenv("PROOFLENS_SPENDING_LIMIT", "a lot")
    assert run("--backend", "claude") == 1
    with pytest.raises(SystemExit):
        run("--spending-limit", "-3")


def test_a_name_that_fits_no_theorem_is_an_error_and_not_an_empty_run(monkeypatch, tmp_path, capsys):
    from types import SimpleNamespace as Some

    from prooflens import __main__ as cli

    seen = []
    doc = Some(theorems=[Some(name=n, id=f"t{i}") for i, n in enumerate(("Imo.descent", "Imo.main", "Other.main", "main_two"))])
    monkeypatch.setattr(cli, "_load_doc", lambda file: doc)
    monkeypatch.setattr(cli, "explain_document", lambda doc, out, backend, only=None, **k: seen.append(only))
    run = lambda *args: cli.main(["explain", str(tmp_path / "x.lean"), *args])

    assert run() == 0 and run("--only", "Imo.main") == 0 and run("--only", "t3") == 0
    assert run("--only", "descent") == 0  # the end of one name, and of no other
    assert seen == [None, "Imo.main", "t3", "Imo.descent"]
    capsys.readouterr()
    assert run("--only", "main") == 1 and "several theorems of this file are called main: Imo.main, Other.main" in capsys.readouterr().err
    assert run("--only", "main_too") == 1 and "no theorem called main_too. Did you mean main_two" in capsys.readouterr().err
    assert run("--only", "xyzzy") == 1 and "no theorem called xyzzy.\n" in capsys.readouterr().err and len(seen) == 4


def test_ollama_on_this_computer_is_not_asked_through_a_proxy(monkeypatch):
    import http.server
    import threading

    from prooflens import firstrun

    class Server(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b'{"models": [{"name": "m"}]}')

        def log_message(self, *args):
            pass

    server = http.server.HTTPServer(("127.0.0.1", 0), Server)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    for name in ("HTTP_PROXY", "http_proxy", "ALL_PROXY"):
        monkeypatch.setenv(name, "http://127.0.0.1:9")
    monkeypatch.setenv("OLLAMA_HOST", f"127.0.0.1:{server.server_address[1]}")
    try:
        assert OllamaBackend("m").installed_models() == ["m"] and firstrun.ollama_running()
    finally:
        server.shutdown()
        server.server_close()
