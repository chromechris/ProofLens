"""Checks the Claude backend and the writer-plus-checker pairing. No request leaves the
machine: the Claude API is replaced by a stand-in, so no key is needed."""
import json
import types
from pathlib import Path

import pytest

from prooflens.backends import (AnswerError, BackendError, ClaudeBackend, OllamaBackend,
                                WithChecker, make_backend)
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
    answer, findings = explain_subproof(WithChecker(writer, checker), thm, thm.root, "mathematician", doc.consts)
    assert findings == [] and len(answer["items"]) == 3
    assert (writer.writes, writer.checks) == (1, 0)  # the writer is never asked to check
    assert (checker.writes, checker.checks) == (0, 3)  # one check per sentence, by the checker
    # Without a checker one model does both.
    alone = Scripted("alone")
    explain_subproof(alone, thm, thm.root, "mathematician", doc.consts)
    assert (alone.writes, alone.checks) == (1, 3)
