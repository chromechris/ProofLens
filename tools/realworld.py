"""Run ProofLens's model-free stages over real proofs from Mathlib and its Archive.

The sample files in examples/ were written for ProofLens. This takes files written
by other people, for other purposes, out of the downloaded Mathlib and reports what
Lean, the tree builder and the Exact reading make of them:

    python tools/realworld.py              # every file in FILES
    python tools/realworld.py Imo1964Q1    # only files whose name contains this
    python tools/realworld.py --reuse      # keep the traces, rebuild only the readings

Copies go to build/realworld/, next to each file's trace and a text dump of its
Exact reading (<name>.exact.txt). No model is involved.
"""
from __future__ import annotations

import json
import shutil
import sys
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from prooflens.extract import ExtractError, extract, mathlib_dir  # noqa: E402
from prooflens.model import build_document  # noqa: E402

# Short competition problems and named theorems (long tactic proofs), then library
# files (many short proofs, in the style most of Mathlib is written in).
FILES = [
    "Archive/Imo/Imo1959Q1.lean",
    "Archive/Imo/Imo1964Q1.lean",
    "Archive/Imo/Imo2019Q1.lean",
    "Archive/Imo/Imo2001Q6.lean",
    "Archive/Imo/Imo1962Q4.lean",
    "Archive/Imo/Imo1960Q1.lean",
    "Archive/Imo/Imo1972Q5.lean",
    "Archive/Imo/Imo2008Q3.lean",
    "Archive/Wiedijk100Theorems/InverseTriangleSum.lean",
    "Archive/Wiedijk100Theorems/PerfectNumbers.lean",
    "Mathlib/Data/Nat/Prime/Infinite.lean",
    "Mathlib/Data/Nat/Factorial/Basic.lean",
    "Mathlib/Data/Nat/GCD/Basic.lean",
    "Mathlib/NumberTheory/Bertrand.lean",
    "Mathlib/NumberTheory/SumFourSquares.lean",
    "Mathlib/RingTheory/Coprime/Lemmas.lean",
    "Mathlib/Topology/MetricSpace/Cauchy.lean",
    "Mathlib/Analysis/SpecificLimits/Basic.lean",
]

OUT = ROOT / "build" / "realworld"
VAGUE = ("Lean records no goals for this step", "neither closes a goal", "goals at once",
         "no visible change", "runs are not listed here")


def exact_dump(doc) -> str:
    lines = []
    for thm in doc.theorems:
        if thm.root is None or thm.status != "verified":
            continue
        lines.append(f"\n=== {thm.name}  (line {thm.start[0]})")
        lines.append(thm.statement)
        if thm.pieces:
            lines.append("  (written as a term: only the tactic blocks inside it are read out)")
        base = thm.root.opening_goal()
        for sub in thm.subproofs():
            if sub is not thm.root:
                lines.append(f"  -- part {sub.id}: {sub.head.splitlines()[0]}")
            for it in sub.exact(None if sub is thm.root else base):  # as the page shows it
                lean = f"[{it['lean']}] " if it["lean"] else ""
                lines.append(f"  {'    ' * it['depth']}{lean}{it['text']}")
    return "\n".join(lines) + "\n"


def main() -> None:
    reuse = "--reuse" in sys.argv  # keep the traces already there; only rebuild the readings
    wanted = [a for a in sys.argv[1:] if not a.startswith("--")]
    stems = Counter(Path(rel).stem for rel in FILES)
    source_root = mathlib_dir() / ".lake" / "packages" / "mathlib"
    OUT.mkdir(parents=True, exist_ok=True)
    kinds: Counter = Counter()
    totals: Counter = Counter()
    print(f"{'file':<28}{'sec':>5}{'proofs':>8}{'ok':>5}{'term':>6}{'error':>7}{'sorry':>7}{'steps':>7}{'parts':>7}")
    for rel in FILES:
        name = Path(rel).stem
        if stems[name] > 1:  # several files are called Basic.lean
            name = f"{Path(rel).parent.name}_{name}"
        if wanted and not any(w.lower() in name.lower() for w in wanted):
            continue
        copy = OUT / f"{name}.lean"
        shutil.copyfile(source_root / rel, copy)
        started = time.time()
        trace_path = OUT / f"{name}.trace.json"
        try:
            if reuse and trace_path.exists():
                trace = json.loads(trace_path.read_text(encoding="utf-8"))
            else:
                trace = extract(copy, trace_path)
        except ExtractError as e:
            print(f"{name:<28} EXTRACTION FAILED: {str(e)[:300]}")
            totals["files_failed"] += 1
            continue
        seconds = time.time() - started
        try:
            doc = build_document(trace, copy.read_text(encoding="utf-8"))
            dump = exact_dump(doc)
        except Exception as e:  # noqa: BLE001 - the point is to find what breaks
            print(f"{name:<28} TREE/READING FAILED: {type(e).__name__}: {e}")
            totals["files_failed"] += 1
            continue
        (OUT / f"{name}.exact.txt").write_text(dump, encoding="utf-8")
        status = Counter(t.status for t in doc.theorems)
        steps = sum(len(t.root.leaves()) for t in doc.theorems if t.root)
        parts = sum(len(t.subproofs()) for t in doc.theorems)
        for t in doc.theorems:
            if t.root and t.status == "verified":
                kinds.update(n.lean_kind.split(".")[-1] for n in t.root.walk() if n.kind == "step")
        totals.update(status)
        totals["steps"] += steps
        totals["files"] += 1
        totals["terms_with_tactic_blocks"] += sum(t.pieces for t in doc.theorems)
        totals["reading_lines"] += sum(line.startswith("  ") and not line.startswith("  --")
                                       for line in dump.splitlines())
        for phrase in VAGUE:  # lines where the fixed rules had little to say
            totals[f"lines saying '{phrase}'"] += dump.count(phrase)
        print(f"{name:<28}{seconds:>5.0f}{len(doc.theorems):>8}{status['verified']:>5}{status['term']:>6}"
              f"{status['error']:>7}{status['incomplete']:>7}{steps:>7}{parts:>7}")
        errors = [m for m in trace.get("messages", []) if m["severity"] == "error"]
        for m in errors[:3]:
            print(f"    line {m['line']}: {m['text'].splitlines()[0][:150]}")
        if len(errors) > 3:
            print(f"    … and {len(errors) - 3} more errors")
    print("\ntotals:", dict(totals))
    print("step kinds:", ", ".join(f"{k} {v}" for k, v in kinds.most_common()))
    (OUT / "summary.json").write_text(json.dumps({"totals": totals, "kinds": kinds}, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
