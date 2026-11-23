"""The language models ProofLens can use to write explanations.

Two backends with the same interface:
  - OllamaBackend: a model running on this machine through Ollama. No account,
    no internet once the model is downloaded. This is the default.
  - ClaudeBackend: the Claude API. Needs an API key and is paid per use.

Both are asked for JSON that follows a schema, so the rest of the program never
has to parse free-form text.
"""
from __future__ import annotations

import json
import os
import urllib.error
import urllib.request

DEFAULT_BACKEND = "ollama"
DEFAULT_OLLAMA_MODEL = "gemma4:12b"
DEFAULT_CLAUDE_MODEL = "claude-opus-5-5"

# If Claude's safety system declines a request, let the API retry it on its
# default fallback model instead of failing the run.
CLAUDE_FALLBACK_BETA = "server-side-fallback-2026-07-01"


class BackendError(Exception):
    """The model could not be reached or did not return a usable answer."""


class AnswerError(BackendError):
    """The model answered, but not usably (cut off, or not the JSON asked for).
    Unlike a connection problem, this concerns one request: others may still work."""


def _ollama_host() -> str:
    host = os.environ.get("OLLAMA_HOST", "").strip() or "127.0.0.1:11434"
    if "://" not in host:
        host = "http://" + host
    # A server told to listen on every address is still reached locally.
    return host.replace("0.0.0.0", "127.0.0.1").rstrip("/")


class OllamaBackend:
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

    def _request(self, path: str, payload: dict | None = None, timeout: float = 900) -> dict:
        data = json.dumps(payload).encode("utf-8") if payload is not None else None
        req = urllib.request.Request(
            self.host + path, data=data, headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            detail = e.read().decode("utf-8", errors="replace")
            try:
                detail = json.loads(detail).get("error", detail)
            except ValueError:
                pass
            raise BackendError(f"Ollama returned an error: {detail}") from e
        except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
            raise BackendError(
                f"could not reach Ollama at {self.host}. Start the Ollama app and try again."
            ) from e

    def installed_models(self, timeout: float = 10) -> list[str]:
        """Names of the models Ollama has downloaded. Raises BackendError if it is not running."""
        return [m["name"] for m in self._request("/api/tags", timeout=timeout).get("models", [])]

    def has_model(self, installed: list[str]) -> bool:
        wanted = self.model if ":" in self.model else self.model + ":latest"
        return wanted in installed

    def prepare(self) -> None:
        """Fail early, with a useful message, if the model is not available."""
        if not self.has_model(self.installed_models()):
            raise BackendError(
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
            "format": schema,
            "stream": False,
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
            reply = self._request("/api/chat", payload)
            text = reply.get("message", {}).get("content", "")
            if reply.get("done_reason") == "length":
                # The model ran out of room: its reasoning filled the window, or it got
                # stuck repeating itself. Asked again unchanged it would do exactly the
                # same (the first attempt leaves nothing to chance), so later attempts
                # get more room, a different draw, and a penalty on repetition.
                last_error = "the answer was cut off"
                options = payload["options"]
                options["num_ctx"] *= 2
                options["num_predict"] *= 2
                options.update(temperature=0.4, seed=attempt + 1, repeat_penalty=1.15)
                continue
            try:
                return json.loads(text)
            except ValueError:
                last_error = "the answer was not valid JSON"
        raise AnswerError(f"{self.model}: {last_error}")


class ClaudeBackend:
    def __init__(self, model: str | None = None):
        self.model = model or DEFAULT_CLAUDE_MODEL
        self.name = f"{self.model} (Claude API)"
        self.cache_key = f"claude/{self.model}"
        self._client = None

    def prepare(self) -> None:
        try:
            import anthropic
        except ImportError as e:
            raise BackendError(
                "the 'anthropic' package is not installed (pip install anthropic)") from e
        self._client = anthropic.Anthropic()

    def complete(self, system: str, context: str, turns: list[dict], schema: dict) -> dict:
        import anthropic

        if self._client is None:
            self.prepare()
        messages = []
        for i, turn in enumerate(turns):
            if i == 0:
                # The trace is the same for every request about a theorem, so cache it.
                content = [
                    {"type": "text", "text": context, "cache_control": {"type": "ephemeral"}},
                    {"type": "text", "text": turn["content"]},
                ]
            else:
                content = turn["content"]
            messages.append({"role": turn["role"], "content": content})
        try:
            with self._client.beta.messages.stream(
                model=self.model,
                max_tokens=64000,
                betas=[CLAUDE_FALLBACK_BETA],
                fallbacks="default",
                system=system,
                output_config={
                    "effort": "high",
                    "format": {"type": "json_schema", "schema": schema},
                },
                messages=messages,
            ) as stream:
                message = stream.get_final_message()
        except anthropic.AuthenticationError as e:
            raise BackendError(
                "the Claude API rejected the credentials (check ANTHROPIC_API_KEY)") from e
        except anthropic.RateLimitError as e:
            raise BackendError("rate limited by the Claude API; try again in a minute") from e
        except anthropic.APIStatusError as e:
            raise BackendError(f"Claude API error {e.status_code}: {e.message}") from e
        except anthropic.APIConnectionError as e:
            raise BackendError("could not reach the Claude API (network problem)") from e
        except anthropic.AnthropicError as e:
            raise BackendError(f"could not call the Claude API: {e}") from e
        if message.stop_reason == "refusal":
            raise AnswerError("the model declined this request")
        if message.stop_reason == "max_tokens":
            raise AnswerError("the answer was cut off")
        text = next((b.text for b in message.content if b.type == "text"), None)
        if text is None:
            raise AnswerError("the model returned no text")
        return json.loads(text)


def make_backend(kind: str | None = None, model: str | None = None, think: bool = False):
    kind = (kind or os.environ.get("PROOFLENS_BACKEND") or DEFAULT_BACKEND).lower()
    model = model or os.environ.get("PROOFLENS_MODEL") or None
    if kind == "ollama":
        return OllamaBackend(model, think=think)
    if kind == "claude":
        return ClaudeBackend(model)
    raise BackendError(f"unknown backend '{kind}' (use 'ollama' or 'claude')")
