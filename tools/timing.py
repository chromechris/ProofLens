"""Where the time of a reading goes: Lean, then every request to the local model by kind.

    python tools/timing.py FILE.lean [--reader mathematician] [--only NAME] [--json OUT]

The reading is written afresh into a temporary folder; nothing saved is read or changed."""
from __future__ import annotations

import argparse
import json
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.stdout.reconfigure(encoding="utf-8")

from prooflens import backends, explain, extract  # noqa: E402
from prooflens.backends import BackendError, OllamaBackend  # noqa: E402
from prooflens.model import build_document  # noqa: E402

KINDS = {id(explain.ANSWER_SCHEMA): "write", id(explain.REVIEW_SCHEMA): "check",
         id(explain.REWRITE_SCHEMA): "rewrite", id(explain.OVERVIEW_SCHEMA): "overview"}


class Timed(OllamaBackend):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.log, self.kind = [], "?"

    def complete(self, system, context, turns, schema):
        self.kind = KINDS.get(id(schema), "?")
        if self.kind == "write" and len(turns) > 1:
            self.kind = "repair"
        return super().complete(system, context, turns, schema)

    def _answer(self, payload, timeout=900):
        began = time.time()
        try:
            reply = super()._answer(payload, timeout)
        except BackendError as e:
            self.log.append({"kind": self.kind + "!", "s": time.time() - began, "ended": str(e), "ctx": 0, "load": 0,
                             "read_s": 0, "write_s": 0, "read": 0, "written": 0, "text": ""})
            print(f"    {self.kind:8} {time.time() - began:6.1f} s  {e}", flush=True)
            raise
        ns = lambda key: reply.get(key, 0) / 1e9  # noqa: E731
        self.log.append({"kind": self.kind, "s": time.time() - began, "load": ns("load_duration"),
                         "read_s": ns("prompt_eval_duration"), "read": reply.get("prompt_eval_count", 0),
                         "write_s": ns("eval_duration"), "written": reply.get("eval_count", 0),
                         "ended": reply.get("done_reason"), "ctx": payload["options"]["num_ctx"],
                         "text": reply.get("message", {}).get("content", "")})
        r = self.log[-1]
        print(f"    {r['kind']:8} {r['s']:6.1f} s  load {r['load']:4.1f}  in {r['read']:5}  out {r['written']:5}  {r['ended']}",
              flush=True)
        return reply


def table(log: list[dict]) -> str:
    rows = defaultdict(lambda: [0, 0.0, 0.0, 0.0, 0.0, 0, 0, 0])
    for r in log:
        for key in (r["kind"], "all"):
            row = rows[key]
            for i, v in enumerate((1, r["s"], r["load"], r["read_s"], r["write_s"], r["read"], r["written"],
                                   r["ended"] == "length")):
                row[i] += v
    out = [f"{'request':9}{'n':>5}{'seconds':>9}{'load':>7}{'reading':>9}{'writing':>9}{'tok in':>9}{'tok out':>9}{'cut off':>9}"]
    for key in sorted(rows, key=lambda k: (k == "all", -rows[k][1])):
        n, s, load, rs, ws, r, w, cut = rows[key]
        out.append(f"{key:9}{n:5}{s:9.1f}{load:7.1f}{rs:9.1f}{ws:9.1f}{r:9}{w:9}{cut:9}")
    return "\n".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--reader", default="mathematician", choices=explain.AUDIENCES)
    parser.add_argument("--only", action="append")
    parser.add_argument("--json", type=Path)
    parser.add_argument("--as-before", action="store_true",
                        help="without the rule for backslashes and the cut of repeating answers, for comparison")
    args = parser.parse_args()
    if args.as_before:
        backends.whole_backslashes = lambda schema: schema
        backends.repeats_itself = lambda text: False
    with tempfile.TemporaryDirectory(prefix="prooflens-timing-") as folder:
        began = time.time()
        env = extract.resolve_env(args.file)
        trace = extract.extract(args.file, Path(folder) / "trace.json", env)
        doc = build_document(trace, args.file.read_text(encoding="utf-8"))
        lean = time.time() - began
        print(f"Lean: {lean:.1f} s, {len(doc.theorems)} proofs", flush=True)
        backend = Timed()
        began = time.time()
        explain.explain_document(doc, Path(folder) / "e.json", backend, only=args.only, audiences=[args.reader],
                                 report=lambda e: e["type"] == "part" and print(
                                     f"  {time.time() - began:6.1f} s  {len(backend.log)} requests", flush=True))
        total = time.time() - began
    print(f"Model and checks: {total:.1f} s, of which ProofLens itself {total - sum(r['s'] for r in backend.log):.1f} s\n")
    print(table(backend.log))
    if args.json:
        args.json.write_text(json.dumps({"lean": lean, "total": total, "log": backend.log}, ensure_ascii=False, indent=1),
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
