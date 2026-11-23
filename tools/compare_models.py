"""Run several local models over the same proofs and compare what they produce.

    python tools/compare_models.py gemma4:12b gpt-oss:20b
    python tools/compare_models.py gemma4:12b gpt-oss:20b --show injective_comp'

Each model's explanations are kept in build/compare/, so a second run only
prints the table (or the side-by-side text with --show). The table reports
speed and how often each model's output tripped the audits. It cannot tell
you which model is more accurate: for that, read the --show output against
Lean's goals (python -m prooflens show FILE).
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from prooflens.backends import BackendError, OllamaBackend  # noqa: E402
from prooflens.explain import AUDIENCES, ExplainError, explain_document, explainable  # noqa: E402
from prooflens.extract import extract  # noqa: E402
from prooflens.model import build_document  # noqa: E402

OUT = ROOT / "build" / "compare"
DEFAULT_FILES = ["examples/Basics.lean", "examples/MathlibBasics.lean"]


def slug(model: str) -> str:
    return re.sub(r"[^\w.-]+", "_", model)


def load_doc(lean_file: Path):
    trace_path = ROOT / "build" / f"{lean_file.stem}.trace.json"
    if trace_path.exists():
        trace = json.loads(trace_path.read_text(encoding="utf-8"))
    else:
        trace = extract(lean_file, trace_path)
    return build_document(trace, lean_file.read_text(encoding="utf-8"))


def run(model: str, lean_file: Path, doc) -> dict:
    """Explain `doc` with `model`, timing only the theorems that were not cached."""
    out_path = OUT / f"{lean_file.stem}.{slug(model)}.json"
    timing_path = out_path.with_suffix(".timing.json")
    timing = json.loads(timing_path.read_text()) if timing_path.exists() else {}
    started: dict[str, float] = {}

    def report(event: dict) -> None:
        if event["type"] == "theorem_start":
            started[event["name"]] = time.monotonic()
            print(f"  {model}: {event['name']}...", file=sys.stderr, flush=True)
        elif event["type"] == "theorem_done" and event["name"] in started:
            timing[event["name"]] = round(time.monotonic() - started[event["name"]], 1)
            timing_path.write_text(json.dumps(timing))

    error = None
    try:
        explain_document(doc, out_path, OllamaBackend(model), report=report)
    except (ExplainError, BackendError) as e:
        error = str(e)
    saved = json.loads(out_path.read_text(encoding="utf-8")) if out_path.exists() else {"theorems": {}}
    names = {t.id: t.name for t in explainable(doc)}
    failed = "; ".join(f"{names.get(tid, tid)}: {why}" for tid, why in saved.get("failed", {}).items())
    return {"entries": saved["theorems"], "timing": timing, "error": error or failed or None}


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8", errors="replace")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("models", nargs="+")
    parser.add_argument("--files", nargs="+", default=DEFAULT_FILES)
    parser.add_argument("--show", metavar="THEOREM", help="print this theorem's explanations from every model")
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)

    totals = {m: {"proofs": 0, "done": 0, "seconds": 0.0, "items": 0, "rule": 0, "review": 0, "errors": []}
              for m in args.models}
    for name in args.files:
        lean_file = (ROOT / name).resolve()
        doc = load_doc(lean_file)
        todo = explainable(doc)
        for model in args.models:
            result = run(model, lean_file, doc)
            t = totals[model]
            t["proofs"] += len(todo)
            if result["error"]:
                t["errors"].append(f"{lean_file.name}: {result['error']}")
            for thm in todo:
                entry = result["entries"].get(thm.id)
                if not entry:
                    continue
                t["done"] += 1
                t["seconds"] += result["timing"].get(thm.name, 0.0)
                t["items"] += sum(len(sp[a]) for sp in entry["subproofs"].values() for a in AUDIENCES)
                t["rule"] += sum(f["source"] == "rule" for f in entry["findings"])
                t["review"] += sum(f["source"] == "model" for f in entry["findings"])
                if args.show == thm.name:
                    print(f"\n===== {thm.name}  —  {model}")
                    for sid, sp in entry["subproofs"].items():
                        print(f"--- [{sid}] {sp['title']}")
                        for audience in AUDIENCES:
                            print(f"  <{audience}>")
                            for i, item in enumerate(sp[audience], 1):
                                cites = ",".join(s[len(thm.id) + 1:] or "all" for s in item["steps"])
                                print(f"   {i}. ({cites}) {item['text']}")
                    for f in entry["findings"]:
                        print(f"  !! [{f['subproof']}] {f['audience']} item {f['item']} ({f['source']}): {f['problem']}")

    print(f"\n{'model':<28}{'proofs':>8}{'sec/proof':>11}{'sentences':>11}{'rule flags':>12}{'review flags':>14}")
    for model, t in totals.items():
        per = t["seconds"] / t["done"] if t["done"] else 0
        print(f"{model:<28}{str(t['done']) + '/' + str(t['proofs']):>8}{per:>11.0f}{t['items']:>11}{t['rule']:>12}{t['review']:>14}")
        for e in t["errors"]:
            print(f"    stopped: {e}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
