"""The language models ProofLens can use to write explanations.

Two backends with the same interface:
  - OllamaBackend: a model running on this machine through Ollama. No account,
    no internet once the model is downloaded. This is the default.
  - ClaudeBackend: the Claude API. Needs an API key and is paid per use.
WithChecker pairs two of them: one writes the sentences, the other checks them.
A third use is `make_summaries`: a backend for the summaries of proofs only.

Both are asked for JSON that follows a schema, so the rest of the program never
has to parse free-form text.
"""
from __future__ import annotations

import http.client
import json
import os
import re
import socket
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

from .stopping import Stopped, when_stopped

DEFAULT_BACKEND = "ollama"
DEFAULT_OLLAMA_MODEL = "gemma4:12b"
DEFAULT_CLAUDE_MODEL = "claude-opus-5-5"

DEFAULT_CLAUDE_EFFORT = "high"
# Room for the model's reasoning and its answer together; an answer is a few hundred tokens.
CLAUDE_MAX_TOKENS = 32000
# For the summaries alone: three times the longest answer in 529 requests. Every request sets
# this much aside from the spending limit until its real cost is known, so it is kept small.
SUMMARY_MAX_TOKENS = 6000
# What a summary costs in dollars: on average, and the dearest of 111.
SUMMARY_COST, SUMMARY_COST_MOST = 0.07, 0.28
DEFAULT_SPENDING_LIMIT = 1.0  # dollars, for one run of the app or of the command line

# If Claude's safety system declines a request, let the API retry it on its
# default fallback model instead of failing the run. Only these models have that.
CLAUDE_FALLBACK_BETA = "server-side-fallback-2026-07-01"
CLAUDE_FALLBACK_MODELS = re.compile(r"claude-(?:opus-5|sonnet-5-5|fable-5|mythos-5)")

# List prices in US dollars per million tokens (input, output, cached input read), for
# the note on what a run cost. Writing to the cache is billed at 1.25 times the input price.
CLAUDE_PRICES = {
    "claude-fable-5-2": (8.0, 40.0, 0.20),
    "claude-opus-5-5": (4.0, 20.0, 0.20),
    "claude-sonnet-5-5": (2.0, 10.0, 0.10),
}


class BackendError(Exception):
    """The model could not be reached or did not return a usable answer."""


class AnswerError(BackendError):
    """The model answered, but not usably (cut off, or not the JSON asked for).
    Unlike a connection problem, this concerns one request: others may still work."""


class NotReady(BackendError):
    """The local model cannot be asked at all: Ollama is not running, or has not got the model."""


class SpendingLimit(BackendError):
    """The next paid request could go over the limit the user set, so it was not sent."""


class Budget:
    """What may be spent on paid requests in one run. The most a request can cost is set aside
    before it is sent and replaced by its real cost afterwards, so what is under way counts too."""

    def __init__(self, limit: float | None = None):
        self.limit = limit
        self.spent = self.held = 0.0
        self.hit = False
        self._lock = threading.Lock()

    def change(self, limit: float | None) -> None:
        with self._lock:
            self.limit, self.hit = limit, False

    def need(self, amount: float) -> None:
        """Raise SpendingLimit unless there is room for `amount`."""
        if self.limit is not None and self.spent + self.held + amount > self.limit + 1e-9:
            self.hit = True
            raise SpendingLimit(f"the spending limit of ${self.limit:.2f} leaves no room for another request "
                                f"(${self.spent:.2f} used)")

    def hold(self, amount: float) -> None:
        with self._lock:
            self.need(amount)
            self.held += amount

    def settle(self, held: float, cost: float) -> None:
        with self._lock:
            self.held -= held
            self.spent += cost


def _ollama_host() -> str:
    host = os.environ.get("OLLAMA_HOST", "").strip() or "127.0.0.1:11434"
    if "://" not in host:
        host = "http://" + host
    # A server told to listen on every address is still reached locally.
    return host.replace("0.0.0.0", "127.0.0.1").rstrip("/")


def ask_ollama(request, timeout: float):
    """`urlopen`, but an Ollama on this computer is asked directly, also where a proxy is set for
    the web: a proxy cannot reach it, and "could not reach Ollama" was all the user learned."""
    address = request if isinstance(request, str) else request.full_url
    if urllib.parse.urlsplit(address).hostname in ("127.0.0.1", "localhost", "::1"):
        return urllib.request.build_opener(urllib.request.ProxyHandler({})).open(request, timeout=timeout)
    return urllib.request.urlopen(request, timeout=timeout)


# What the text fields of an answer may hold, in the spelling of JSON: any character, but a
# backslash only as `\\` (one backslash of LaTeX) or before a quotation mark. JSON also has
# `\t`, `\n` and the like, and a model held to valid JSON that has written one backslash
# where two were due can only go on with one of those letters: it wants `\sum`, may not, and
# writes `\textstyle` for ever, or `\notin` for `\in`, which is a wrong formula. After the
# pair must come something LaTeX has a backslash before: given leave to go on otherwise, the
# model wrote more backslashes, or `\/` for `\in`. Two pairs are LaTeX's line break, needed
# only in a definition by cases, and there a space follows.
PLAIN_TEXT = r'^([^"\\\x00-\x1f]|\\\\[A-Za-z {}()|#%&_$,;:!]|\\\\\\\\ [^"\\\x00-\x1f]|\\")*$'


def whole_backslashes(schema):
    """`schema` with every free text held to PLAIN_TEXT."""
    if isinstance(schema, list):
        return [whole_backslashes(s) for s in schema]
    if not isinstance(schema, dict):
        return schema
    out = {key: whole_backslashes(value) for key, value in schema.items()}
    if out.get("type") == "string" and "enum" not in out:
        out["pattern"] = PLAIN_TEXT
    return out


def repeats_itself(text: str, longest: int = 80, least: int = 240) -> bool:
    """Whether the end of `text` is one short piece over and over: at least six times, and
    `least` characters of it. Spaces alone count too (a model that only indents)."""
    for size in range(1, longest + 1):
        span = max(6 * size, least)
        if len(text) >= span and text[-span:-size] == text[-span + size:]:
            return True
    return False


class OllamaBackend:
    used: set = set()  # (server, model) pairs that were asked for something

    def __init__(self, model: str | None = None, think: bool = False):
        self.model = model or DEFAULT_OLLAMA_MODEL
        # Letting the model reason before it answers was roughly ten times slower on
        # the sample proofs, so it is opt-in.
        self.think = think
        self.host = _ollama_host()
        self.name = f"{self.model} (local, via Ollama)"
        # Identifies what produced an explanation, for reusing saved results.
        self.cache_key = f"ollama/{self.model}/think={int(think)}"
        self._think: bool | None = None  # decided on first use
        self._capabilities: list[str] = []
        # Set by whoever runs the work: asked, while the model writes, whether to give up.
        self.should_stop = None

    def _answer(self, payload: dict, timeout: float = 900) -> dict:
        """One answer of the model, read as it is written. Writing ends early if `should_stop`
        says so (Stopped is raised), or if the model has fallen into repeating itself (the
        answer then counts as cut off). Closing the connection makes Ollama drop the request."""
        where = urllib.parse.urlsplit(self.host)
        kind = http.client.HTTPSConnection if where.scheme == "https" else http.client.HTTPConnection
        conn = kind(where.netloc, timeout=timeout)
        stopped = self.should_stop or (lambda: False)

        def hang_up() -> None:
            try:
                conn.sock.shutdown(socket.SHUT_RDWR)
            except (OSError, AttributeError):
                pass

        content, reply, unchecked = "", {}, 0
        try:
            conn.connect()
            self.used.add((self.host, self.model))
            with when_stopped(self.should_stop, hang_up):
                conn.request("POST", where.path + "/api/chat", json.dumps({**payload, "stream": True}).encode("utf-8"),
                             {"Content-Type": "application/json"})
                resp = conn.getresponse()
                if resp.status != 200:
                    body = resp.read().decode("utf-8", errors="replace")
                    try:
                        body = json.loads(body).get("error", body)
                    except ValueError:
                        pass
                    raise BackendError(f"Ollama returned an error: {body}")
                for line in resp:
                    if not line.strip():
                        continue
                    reply = json.loads(line)
                    if reply.get("error"):
                        raise BackendError(f"Ollama returned an error: {reply['error']}")
                    piece = reply.get("message", {}).get("content", "")
                    content += piece
                    unchecked += len(piece)
                    if unchecked >= 200:
                        unchecked = 0
                        if repeats_itself(content):
                            return {"done_reason": "length", "repeating": True, "message": {"content": content}}
        except (OSError, http.client.HTTPException, ValueError) as e:
            if stopped():
                raise Stopped() from None
            raise NotReady(
                f"could not reach Ollama at {self.host}. Start the Ollama app and try again.") from e
        finally:
            conn.close()
        if not reply.get("done"):
            if stopped():
                raise Stopped()
            raise BackendError("Ollama broke off in the middle of an answer. Try again.")
        return {**reply, "message": {"content": content}}

    def _request(self, path: str, payload: dict | None = None, timeout: float = 900) -> dict:
        data = json.dumps(payload).encode("utf-8") if payload is not None else None
        req = urllib.request.Request(
            self.host + path, data=data, headers={"Content-Type": "application/json"})
        try:
            with ask_ollama(req, timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            detail = e.read().decode("utf-8", errors="replace")
            try:
                detail = json.loads(detail).get("error", detail)
            except ValueError:
                pass
            raise BackendError(f"Ollama returned an error: {detail}") from e
        except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
            raise NotReady(
                f"could not reach Ollama at {self.host}. Start the Ollama app and try again."
            ) from e

    def installed_models(self, timeout: float = 10) -> list[str]:
        """Names of the models Ollama has downloaded. Raises BackendError if it is not running."""
        return [m["name"] for m in self._request("/api/tags", timeout=timeout).get("models", [])]

    def in_memory(self, timeout: float = 10) -> bool:
        """Whether Ollama has the model loaded. Until then the first answer waits for that, which
        takes minutes where the file is read from disk for the first time."""
        loaded = self._request("/api/ps", timeout=timeout).get("models", [])
        return self.has_model([m["name"] for m in loaded])

    def has_model(self, installed: list[str]) -> bool:
        wanted = self.model if ":" in self.model else self.model + ":latest"
        return wanted in installed

    def prepare(self) -> None:
        """Fail early, with a useful message, if the model is not available."""
        if not self.has_model(self.installed_models()):
            raise NotReady(
                f"the model '{self.model}' is not downloaded yet. Run:  ollama pull {self.model}")
        info = self._request("/api/show", {"model": self.model}, timeout=30)
        self._capabilities = info.get("capabilities", [])
        self._think = self.think and "thinking" in self._capabilities
        if self._think:
            self.name = f"{self.model} (local, via Ollama, with reasoning)"

    def complete(self, system: str, context: str, turns: list[dict], schema: dict) -> dict:
        if self._think is None:
            self.prepare()
        messages = [{"role": "system", "content": system}]
        for i, turn in enumerate(turns):
            content = turn["content"] if i else context + "\n\n" + turn["content"]
            messages.append({"role": turn["role"], "content": content})
        # Room for the whole trace: Ollama's default context is short and would
        # silently cut the proof off. Reasoning is written into the same window, so
        # it gets twice the room. PROOFLENS_NUM_CTX overrides this, for a model
        # that only just fits in video memory.
        num_ctx = int(os.environ.get("PROOFLENS_NUM_CTX") or (32768 if self._think else 16384))
        payload = {
            "model": self.model,
            "messages": messages,
            "format": whole_backslashes(schema),
            # An explanation is a few hundred tokens. The cap on the answer catches a
            # model that has fallen into repeating itself, long before the window fills.
            "options": {"temperature": 0, "num_ctx": num_ctx,
                        "num_predict": 8192 if self._think else 3072},
        }
        if os.environ.get("PROOFLENS_NUM_GPU"):
            # How many of the model's layers go on the graphics card. 0 keeps it on the
            # processor: several times slower, but usable while the card is busy.
            payload["options"]["num_gpu"] = int(os.environ["PROOFLENS_NUM_GPU"])
        if "thinking" in self._capabilities:
            if self.model.startswith("gpt-oss"):
                # This family always reasons; it only lets you choose how much.
                payload["think"] = "medium" if self._think else "low"
            else:
                payload["think"] = bool(self._think)
        last_error = "no answer"
        for attempt in range(3):
            try:
                reply = self._answer(payload)
            except BackendError as e:
                # Ollama stops a model that writes the same token over and over, and
                # reports it as a server error. That is one answer gone wrong, not a
                # server that cannot be used: it is treated like an answer cut off.
                if "token repeat limit" not in str(e):
                    raise
                reply = {"done_reason": "length", "repeating": True}
            text = reply.get("message", {}).get("content", "")
            if reply.get("done_reason") == "length":
                # The model ran out of room: its reasoning filled the window, or it got
                # stuck repeating itself. Asked again unchanged it would do exactly the
                # same (the first attempt leaves nothing to chance), so later attempts
                # get more room, a different draw, and a penalty on repetition.
                last_error = "the answer was cut off"
                options = payload["options"]
                if not reply.get("repeating"):
                    # A larger window has the model loaded anew, now and again for the next
                    # question, which takes a while: only where the longer answer does not fit.
                    options["num_predict"] *= 2
                    asked = reply.get("prompt_eval_count")
                    if not asked or asked + options["num_predict"] > options["num_ctx"]:
                        options["num_ctx"] *= 2
                options.update(temperature=0.4, seed=attempt + 1, repeat_penalty=1.15)
                continue
            try:
                return json.loads(text)
            except ValueError:
                last_error = "the answer was not valid JSON"
        raise AnswerError(f"{self.model}: {last_error}")


def let_go_of_models(timeout: float = 5) -> None:
    """Have Ollama take the models that were used here out of memory now, and not after the five
    minutes it waits by itself. Not on another computer's Ollama, which others may be using."""
    for host, model in list(OllamaBackend.used):
        if urllib.parse.urlsplit(host).hostname in ("127.0.0.1", "localhost", "::1"):
            try:
                OllamaBackend(model)._request("/api/generate", {"model": model, "keep_alive": 0}, timeout=timeout)
            except (BackendError, OSError, ValueError):
                pass  # it is not running any more
    OllamaBackend.used.clear()


class ClaudeBackend:
    def __init__(self, model: str | None = None, effort: str | None = None,
                 budget: Budget | None = None, max_tokens: int = CLAUDE_MAX_TOKENS):
        self.model = model or DEFAULT_CLAUDE_MODEL
        self.budget = budget or Budget()
        self.max_tokens = max_tokens
        self.unconfirmed = 0.0  # dollars counted without being told: a request that broke off, say
        # How hard the model thinks before it answers. Checking a sentence against its
        # lines is where a slip costs most, so the default is not the cheapest.
        self.effort = (effort or os.environ.get("PROOFLENS_CLAUDE_EFFORT") or DEFAULT_CLAUDE_EFFORT).lower()
        self.name = f"{self.model} (Claude API)"
        self.cache_key = f"claude/{self.model}/effort={self.effort}"
        self.usage = {"requests": 0, "input": 0, "cache_read": 0, "cache_write": 0, "output": 0}
        self._client = None

    def prepare(self) -> None:
        try:
            import anthropic
        except ImportError as e:
            raise BackendError(
                "the 'anthropic' package is not installed (pip install anthropic)") from e
        missing = ("no key for the Claude API was found. Set the environment variable "
                   "ANTHROPIC_API_KEY to your key and start again.")
        try:
            client = anthropic.Anthropic(max_retries=0)  # `complete` tries again itself, and counts
        except anthropic.AnthropicError as e:  # e.g. a saved sign-in that cannot be read
            raise BackendError(missing) from e
        # Without credentials the SDK fails only at the first request, and not with one
        # of its own errors. Say now what is missing.
        if not (client.api_key or client.auth_token or getattr(client, "credentials", None)):
            raise BackendError(missing)
        self._client = client

    def _request(self, system: str, context: str, turns: list[dict], schema: dict) -> dict:
        """The arguments of one request. What repeats from request to request comes first
        and is marked for caching: the instructions, then the part of the proof."""
        messages = []
        for i, turn in enumerate(turns):
            content = turn["content"]
            if i == 0 and context:  # an empty text block would be refused
                content = [
                    {"type": "text", "text": context, "cache_control": {"type": "ephemeral"}},
                    {"type": "text", "text": turn["content"]},
                ]
            messages.append({"role": turn["role"], "content": content})
        output = {"format": {"type": "json_schema", "schema": schema}}
        if not self.model.startswith("claude-haiku-4"):  # that model has no effort setting
            output["effort"] = self.effort
        return {
            "model": self.model,
            "max_tokens": self.max_tokens,
            "system": [{"type": "text", "text": system, "cache_control": {"type": "ephemeral"}}],
            "output_config": output,
            "messages": messages,
        }

    def _most(self, request: dict) -> float:
        """The most `request` can cost. A token is at least one byte of text."""
        price = CLAUDE_PRICES.get(self.model)
        if price is None:
            if self.budget.limit is None:
                return 0.0
            raise BackendError(f"no price is known for {self.model}, so a spending limit cannot be kept with it")
        size = len(json.dumps(request, ensure_ascii=False).encode("utf-8")) + 2000
        return (size * price[0] * 1.25 + request["max_tokens"] * price[1]) / 1e6

    def check_room(self) -> None:
        """Whether a whole summary still fits the limit: one that is broken off is paid for in vain."""
        self.budget.need(SUMMARY_COST_MOST)

    def complete(self, system: str, context: str, turns: list[dict], schema: dict) -> dict:
        import anthropic

        if self._client is None:
            self.prepare()
        request = self._request(system, context, turns, schema)
        for wait in (1, 4, None):
            held = self._most(request)
            self.budget.hold(held)
            self._opened, cost = False, None
            before = self._used() + self.unconfirmed
            try:
                return self._send(request)
            except (anthropic.APIStatusError, anthropic.APIConnectionError, BackendError) as e:
                cause = e if isinstance(e, anthropic.AnthropicError) else e.__cause__
                refused = isinstance(cause, anthropic.APIStatusError)
                unsent = type(getattr(cause, "__cause__", None)).__name__ in ("ConnectError", "ConnectTimeout")
                if not self._opened and (refused or unsent):
                    cost = 0.0  # turned down, or never got there: nothing is charged
                    busy = refused and (cause.status_code == 429 or cause.status_code >= 500)
                    if wait and (busy or unsent):
                        time.sleep(wait)
                        continue
                raise
            finally:
                if self._used() + self.unconfirmed > before:
                    cost = self._used() + self.unconfirmed - before
                elif cost is None:  # broke off midway: it may have been charged, so the most is counted
                    cost = held
                    self.unconfirmed += held
                self.budget.settle(held, cost)

    def _send(self, request: dict) -> dict:
        import anthropic

        try:
            if CLAUDE_FALLBACK_MODELS.match(self.model):
                # If the safety system declines a request, the API retries it on its
                # default fallback model instead of failing the run.
                stream = self._client.beta.messages.stream(
                    **request, betas=[CLAUDE_FALLBACK_BETA], fallbacks="default")
            else:
                stream = self._client.messages.stream(**request)
            with stream as events:
                self._opened = True
                message = events.get_final_message()
        except anthropic.AuthenticationError as e:
            raise BackendError(
                "the Claude API rejected the key (check ANTHROPIC_API_KEY)") from e
        except anthropic.PermissionDeniedError as e:
            raise BackendError(f"the Claude API refused access to {self.model}: {e.message}") from e
        except anthropic.NotFoundError as e:
            raise BackendError(f"the Claude API does not know the model '{self.model}'") from e
        except anthropic.RateLimitError as e:
            raise BackendError("rate limited by the Claude API; try again in a minute") from e
        except anthropic.APIStatusError as e:
            raise BackendError(f"Claude API error {e.status_code}: {e.message}") from e
        except anthropic.APIConnectionError as e:
            raise BackendError("could not reach the Claude API (network problem)") from e
        except anthropic.AnthropicError as e:
            raise BackendError(f"could not call the Claude API: {e}") from e
        except Exception as e:  # the connection broke in the middle of an answer
            if not self._opened:
                raise
            raise BackendError("the connection to the Claude API broke off in the middle of an answer") from e
        before = self._used()
        self._count(message.usage)
        if not (getattr(message, "model", None) or self.model).startswith(self.model):
            # The fallback model answered, at a price not known here: counted twice over.
            self.unconfirmed += self._used() - before
        if message.stop_reason == "refusal":
            raise AnswerError("the model declined this request")
        if message.stop_reason == "max_tokens":
            raise AnswerError("the answer was cut off")
        text = next((b.text for b in message.content if b.type == "text"), None)
        if text is None:
            raise AnswerError("the model returned no text")
        try:
            return json.loads(text)
        except ValueError as e:
            raise AnswerError("the answer was not valid JSON") from e

    def _count(self, usage) -> None:
        self.usage["requests"] += 1
        for ours, theirs in (("input", "input_tokens"), ("cache_read", "cache_read_input_tokens"),
                             ("cache_write", "cache_creation_input_tokens"), ("output", "output_tokens")):
            self.usage[ours] += getattr(usage, theirs, 0) or 0

    def cost(self) -> float | None:
        """What was used so far, in dollars at the list price; None where that is not known."""
        return self._used() + self.unconfirmed if self.model in CLAUDE_PRICES else None

    def _used(self) -> float:
        in_, out, read = CLAUDE_PRICES.get(self.model, (0.0, 0.0, 0.0))
        u = self.usage
        return (u["input"] * in_ + u["cache_write"] * in_ * 1.25 + u["cache_read"] * read + u["output"] * out) / 1e6

    def cost_note(self) -> str:
        """What this run used, and roughly what that costs at the list price."""
        u = self.usage
        if not u["requests"]:
            return ""
        note = (f"{self.model}: {u['requests']} requests, {u['input'] + u['cache_read'] + u['cache_write']:,} "
                f"tokens in ({u['cache_read']:,} of them read from cache), {u['output']:,} tokens out")
        if (cost := self.cost()) is not None:
            note += f"; about ${cost:.2f} at list prices"
        if self.unconfirmed:
            note += f" (${self.unconfirmed:.2f} of it a guess, for requests whose cost was not reported)"
        return note


class WithChecker:
    """One model writes the sentences and another checks each of them against its lines.
    Checking is the smaller job (a sentence and a few lines per request), so a stronger
    model can be afforded there while a local one writes."""

    def __init__(self, writer, checker):
        self.writer, self.checker = writer, checker
        self.cache_key = f"{writer.cache_key}+checked-by:{checker.cache_key}"

    @property
    def name(self) -> str:
        return f"{self.writer.name}, checked by {self.checker.name}"

    def __getattr__(self, name):  # everything else is the writer's
        return getattr(self.writer, name)

    def prepare(self) -> None:
        self.writer.prepare()
        self.checker.prepare()

    def complete(self, *args, **kwargs) -> dict:
        return self.writer.complete(*args, **kwargs)

    def cost_note(self) -> str:
        return "; ".join(note for b in (self.writer, self.checker)
                         if (note := getattr(b, "cost_note", lambda: "")()))


def _one_backend(kind: str, model: str | None, think: bool = False, **claude):
    if kind == "ollama":
        return OllamaBackend(model, think=think)
    if kind == "claude":
        return ClaudeBackend(model, **claude)
    raise BackendError(f"unknown backend '{kind}' (use 'ollama' or 'claude')")


def make_backend(kind: str | None = None, model: str | None = None, think: bool = False,
                 checker: str | None = None, budget: Budget | None = None):
    """`budget`: what the paid models may spend together. `checker`: a second model to check the sentences, written `claude`, `ollama`, or
    with its model as in `claude:claude-sonnet-5-5`."""
    kind = (kind or os.environ.get("PROOFLENS_BACKEND") or DEFAULT_BACKEND).lower()
    backend = _one_backend(kind, model or os.environ.get("PROOFLENS_MODEL") or None, think, budget=budget)
    checker = checker or os.environ.get("PROOFLENS_CHECKER") or None
    if checker:
        checker_kind, _, checker_model = checker.partition(":")
        backend = WithChecker(backend, _one_backend(checker_kind.lower(), checker_model or None, budget=budget))
    return backend


def make_summaries(spec: str | None = None, budget: Budget | None = None):
    """The backend that writes and checks the summaries ("In short") alone, written like a
    checker (`claude`, `claude:<model>`), or None: then the model of the steps writes them too."""
    spec = spec or os.environ.get("PROOFLENS_SUMMARIES") or None
    if not spec:
        return None
    kind, _, model = spec.partition(":")
    return _one_backend(kind.lower(), model or None, budget=budget, max_tokens=SUMMARY_MAX_TOKENS)
