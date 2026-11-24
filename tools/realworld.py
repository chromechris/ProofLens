"""Run ProofLens's model-free stages over real proofs from Mathlib and its Archive.

The sample files in examples/ were written for ProofLens. This takes files written
by other people, for other purposes, out of the downloaded Mathlib and reports what
Lean, the tree builder and the Exact reading make of them:

    python tools/realworld.py              # every file in FILES
    python tools/realworld.py Imo1964Q1    # only files whose name contains this
    python tools/realworld.py --reuse      # keep the traces, rebuild only the readings
    python tools/realworld.py --explain    # have the model explain the proofs in SELECTION
                                           #   --samples: the two sample files as well
                                           #   --share-gpu: wait while another program uses the card
    python tools/realworld.py --bundle     # write audit bundles for SELECTION
                                           # (PROOFLENS_BACKEND / PROOFLENS_CHECKER choose the model;
                                           #  PROOFLENS_RUN_TAG keeps its readings in files of their own)
                                           #   (what an auditor is told: tools/audit_instructions.txt)

Copies go to build/realworld/, next to each file's trace and a text dump of its
Exact reading (<name>.exact.txt). No model is involved.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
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

# The proofs given to the model and to the auditors: short to medium ones of every
# kind above, two of them terms with tactic blocks inside.
SELECTION = {
    "Imo1964Q1": ["imo1964_q1a", "imo1964_q1b", "Imo1964Q1.two_pow_mod_seven"],
    "Imo2001Q6": ["imo2001_q6"],
    "Imo1962Q4": ["Imo1962Q4.solve_cos2_half", "imo1962_q4"],
    "Imo2008Q3": ["imo2008_q3"],
    "InverseTriangleSum": ["Theorems100.inverse_triangle_sum"],
    "PerfectNumbers": ["Theorems100.Nat.perfect_two_pow_mul_mersenne_of_prime",
                       "Theorems100.Nat.even_and_perfect_iff"],
    "Infinite": ["Nat.not_bddAbove_setOfPred_prime"],
    "Factorial_Basic": ["Nat.factorial_lt", "Nat.factorial_inj", "Nat.lt_factorial_self",
                        "Nat.descFactorial_le_pow"],
    "GCD_Basic": ["Nat.Coprime.lcm_eq_mul", "Nat.pow_sub_one_gcd_pow_sub_one"],
    "Bertrand": ["Nat.exists_prime_lt_and_le_two_mul", "bertrand_main_inequality"],
    "SumFourSquares": ["Nat.sum_four_squares"],
    "Lemmas": ["IsCoprime.prod_left"],
    "Cauchy": ["cauchySeq_bdd"],
    "SpecificLimits_Basic": ["tendsto_pow_atTop_nhds_zero_iff", "sum_geometric_two_le"],
}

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


def load(name: str):
    trace = json.loads((OUT / f"{name}.trace.json").read_text(encoding="utf-8"))
    return build_document(trace, (OUT / f"{name}.lean").read_text(encoding="utf-8"))


def gpu_used_mb() -> int | None:
    """Graphics memory in use, by anyone; None where that cannot be asked."""
    try:
        out = subprocess.run(["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
                             capture_output=True, text=True, timeout=20).stdout
        return int(out.split()[0])
    except (OSError, ValueError, IndexError, subprocess.TimeoutExpired):
        return None


class Polite:
    """A backend that shares the graphics card: it starts only when nobody else is
    using the card, and when someone else starts, it unloads its model and waits."""
    IDLE_MB = 3500  # the card counts as free below this
    CALM_SECONDS = 60  # ... for this long
    HEADROOM_MB = 3000  # others may use this much beside our model before we yield

    def __init__(self, backend):
        self.backend = backend
        self.with_us: int | None = None  # memory in use when only our model is loaded

    def __getattr__(self, name):
        return getattr(self.backend, name)

    def _wait_until_free(self) -> None:
        try:  # our own model, left loaded by an earlier run, must not look like someone else
            self.backend._request("/api/generate", {"model": self.backend.model, "keep_alive": 0})
        except Exception:  # noqa: BLE001  (not loaded, or Ollama not up yet: nothing to unload)
            pass
        calm, told = 0, False
        while calm < self.CALM_SECONDS:
            used = gpu_used_mb()
            if used is None:
                return
            calm = calm + 5 if used < self.IDLE_MB else 0
            if calm == 0 and not told:
                print(f"    (graphics card in use by another program, waiting; {time.strftime('%H:%M')})", flush=True)
                told = True
            time.sleep(5)
        if told:
            print(f"    (graphics card free, continuing; {time.strftime('%H:%M')})", flush=True)

    def complete(self, *args, **kwargs):
        used = gpu_used_mb()
        if used is not None:
            if self.with_us is None:
                self._wait_until_free()
            elif used > self.with_us + self.HEADROOM_MB:
                # Someone else has started: give the card back before asking for anything.
                self.with_us = None
                self._wait_until_free()
        reply = self.backend.complete(*args, **kwargs)
        if self.with_us is None:
            self.with_us = gpu_used_mb()
        return reply


def tag() -> str:
    """Set PROOFLENS_RUN_TAG to keep the readings of another model beside the usual ones:
    with the tag `opus` they go to <name>.opus.explanations.json and audit-opus/, and the
    readings of the default model are left alone."""
    label = os.environ.get("PROOFLENS_RUN_TAG", "").strip()
    return f".{label}" if label else ""


def explain_samples(backend) -> None:
    """The two sample files, into build/ where the command line keeps them."""
    from prooflens.explain import explain_document
    from prooflens.render import render

    for stem in ("Basics", "MathlibBasics"):
        trace = json.loads((ROOT / "build" / f"{stem}.trace.json").read_text(encoding="utf-8"))
        doc = build_document(trace, (ROOT / "examples" / f"{stem}.lean").read_text(encoding="utf-8"))
        print(f"== {stem}", flush=True)
        result = explain_document(doc, ROOT / "build" / f"{stem}{tag()}.explanations.json", backend)
        render(doc, result, ROOT / "build" / f"{stem}{tag()}.html")


def explain_selection() -> None:
    """Have the model explain the proofs in SELECTION (traces must exist already).
    With --samples the two sample files are explained first; with --share-gpu the run
    keeps out of the way of any other program using the graphics card."""
    from prooflens.backends import make_backend
    from prooflens.explain import explain_document
    from prooflens.render import render

    backend = make_backend(None, None, False)
    if "--share-gpu" in sys.argv:
        backend = Polite(backend)
    started = time.time()
    if "--samples" in sys.argv:
        explain_samples(backend)
    named = [a for a in sys.argv[1:] if not a.startswith("--")]  # only these proofs, if given
    for name, wanted in SELECTION.items():
        wanted = [w for w in wanted if not named or w in named]
        if not wanted:
            continue
        doc = load(name)
        missing = set(wanted) - {t.name for t in doc.theorems}
        if missing:
            print(f"{name}: no such proofs: {sorted(missing)}")
        out = OUT / f"{name}{tag()}.explanations.json"
        print(f"== {name}", flush=True)
        result = explain_document(doc, out, backend, only=wanted)
        for tid, error in result["failed"].items():
            print(f"  FAILED {doc.theorem(tid).name}: {error}", flush=True)
        render(doc, result, OUT / f"{name}{tag()}.html")
    print(f"done in {(time.time() - started) / 60:.1f} minutes")
    used = getattr(backend, "cost_note", lambda: "")()  # set PROOFLENS_BACKEND or PROOFLENS_CHECKER to claude
    if used:
        print(f"used: {used}")


def audit_bundles(per_bundle: int = 5) -> None:
    """Write what an auditor needs for the proofs in SELECTION: Lean's raw goals around
    every step (no computed effect lines), then the texts to check against them."""
    from prooflens.explain import AUDIENCES

    sources = [(name, wanted, load(name), OUT / f"{name}{tag()}.explanations.json")
               for name, wanted in SELECTION.items()]
    for stem in ("Basics", "MathlibBasics"):  # the sample files: every proof explained in them
        trace = json.loads((ROOT / "build" / f"{stem}.trace.json").read_text(encoding="utf-8"))
        doc = build_document(trace, (ROOT / "examples" / f"{stem}.lean").read_text(encoding="utf-8"))
        sources.append((stem, None, doc, ROOT / "build" / f"{stem}{tag()}.explanations.json"))
    blocks, sample_blocks = [], []
    for name, wanted, doc, saved_path in sources:
        saved = {}
        if saved_path.exists():
            saved = json.loads(saved_path.read_text(encoding="utf-8"))["theorems"]
        for thm in doc.theorems:
            if (thm.name not in wanted) if wanted is not None else (thm.id not in saved):
                continue
            out = ["=" * 100, f"THEOREM {thm.name}   (file {name}.lean)", "LEAN SOURCE:",
                   doc.source.slice(thm.start, thm.end), ""]
            if thm.pieces:
                out += ["NOTE: this proof is a term. Lean recorded goals only for the tactic blocks inside it.", ""]
            out.append("LEAN'S RECORD OF EACH STEP (ground truth; goals exactly as Lean printed them):")
            for n in thm.root.walk():
                if n.kind == "proof":
                    continue
                out.append(f"--- step [{n.id}]: {n.head}")
                if n.synthetic:
                    out.append("    (a link of a calc chain; Lean recorded no goals for the link itself)")
                    continue
                runs = n.runs if len(n.runs) > 1 else [(n.goals_before, n.goals_after)]
                for r, (before, after) in enumerate(runs[:6], 1):
                    if len(runs) > 1:
                        out.append(f"    RUN {r} of {len(runs)} (Lean ran this step once per goal):")
                    for label, goals in (("ALL PENDING GOALS BEFORE", before), ("ALL PENDING GOALS AFTER", after)):
                        out.append(f"    {label}:" + ("" if goals else " none"))
                        for g in goals:
                            out.append("      goal " + g["id"] + (f" (case {g['tag']})" if g.get("tag") else ""))
                            out.extend("        " + line for line in g["pretty"].splitlines())
            base = thm.root.opening_goal()
            out += ["", "EXACT READING TO AUDIT (built by fixed rules; [..] is the Lean step a line is about):"]
            k = 0
            for sub in thm.subproofs():
                out.append(f"  -- part {sub.id}" + ("" if sub is thm.root else f": {sub.head.splitlines()[0]}"))
                for it in sub.exact(None if sub is thm.root else base):
                    k += 1
                    lean = f"[{it['steps'][0]}: {it['lean']}] " if it["lean"] else f"[about {it['steps'][0]}] "
                    out.append(f"  E{k} {'    ' * it['depth']}{lean}{it['text']}")
            entry = saved.get(thm.id)
            if entry:
                out += ["", "MODEL-WRITTEN EXPLANATIONS TO AUDIT (each sentence cites the steps it describes):"]
                k = 0
                for sub_id, sub in entry["subproofs"].items():
                    for aud in AUDIENCES:
                        out.append(f"  -- part {sub_id}, reader: {aud}")
                        for item in sub[aud]:
                            if item.get("exact"):  # a line of the Exact reading, audited above
                                out.append(f"       (here the page shows the exact line about {item['steps'][0]})")
                                continue
                            k += 1
                            out.append(f"  M{k} [{', '.join(item['steps'])}] {item['text']}")
            (blocks if wanted is not None else sample_blocks).append("\n".join(out) + "\n")
    folder = OUT / ("audit" + tag().replace(".", "-"))
    folder.mkdir(exist_ok=True)
    for old in folder.glob("*.txt"):
        old.unlink()
    path = folder / "samples.txt"
    path.write_text("\n".join(sample_blocks), encoding="utf-8")
    print(path, f"{path.stat().st_size // 1024} KB, {len(sample_blocks)} proofs")
    for i in range(0, len(blocks), per_bundle):
        path = folder / f"bundle_{i // per_bundle + 1}.txt"
        path.write_text("\n".join(blocks[i:i + per_bundle]), encoding="utf-8")
        print(path, f"{path.stat().st_size // 1024} KB, {len(blocks[i:i + per_bundle])} proofs")


def main() -> None:
    if "--explain" in sys.argv:
        return explain_selection()
    if "--bundle" in sys.argv:
        return audit_bundles()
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
        # Self-check: every hypothesis name we show must be one Lean printed for that goal.
        for t in trace["tactics"]:
            for g in t["goalsBefore"] + t["goalsAfter"]:
                printed = set(g["pretty"].replace("\n", " ").split())
                totals["hypotheses"] += len(g["hyps"])
                totals["hypothesis names Lean did not print"] += sum(h["name"] not in printed for h in g["hyps"])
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
