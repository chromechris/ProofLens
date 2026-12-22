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
    python tools/realworld.py --fresh ...  # the same stages for the second set of files, FRESH_FILES,
                                           #   kept apart in build/fresh/ (see FRESH below)
    python tools/realworld.py --fresh --pick   # which proof of each fresh file the rule selects
    python tools/realworld.py --fresh2 ...     # a third set, FRESH2_FILES, in build/fresh2/
    python tools/realworld.py --sample         # audit bundles for a random sample of all the proofs
                                               #   Lean accepted in the three sets (build/sample/)
    python tools/realworld.py --cover          # ... and for one proof with each kind of tactic step
                                               #   that no audited proof has (build/cover/)
    python tools/realworld.py --sample2        # ... and for a second random sample, of the proofs
                                               #   none of the above took (build/sample2/)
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

# A second set, chosen after every rule of the Exact reading and of the checks had been
# written against the proofs above, to see what holds on proofs nobody tuned for. The
# files were picked by subject before any of them was read by ProofLens: five from the
# Archive, eight from the library, in areas the first set does not have. From each file
# one proof is taken by a fixed rule (`pick`): the first one Lean accepts, in the order
# of the file, that has between PICK_MIN and PICK_MAX tactic steps.
FRESH_FILES = [
    "Archive/Imo/Imo1977Q6.lean",
    "Archive/Imo/Imo2020Q2.lean",
    "Archive/Imo/Imo1975Q1.lean",
    "Archive/Wiedijk100Theorems/BirthdayProblem.lean",
    "Archive/MiuLanguage/Basic.lean",
    "Mathlib/Order/Lattice.lean",
    "Mathlib/Data/Int/GCD.lean",
    "Mathlib/Combinatorics/Pigeonhole.lean",
    "Mathlib/Data/Nat/Choose/Basic.lean",
    "Mathlib/Data/Nat/Fib/Basic.lean",
    "Mathlib/LinearAlgebra/Matrix/Trace.lean",
    "Mathlib/Data/Rat/Floor.lean",
    "Mathlib/Analysis/SpecialFunctions/Log/Basic.lean",
]
PICK_MIN, PICK_MAX = 6, 30
FRESH: dict[str, list[str]] = {  # as `--fresh --pick` printed it; nothing was left out or swapped
    "Imo1977Q6": ["Imo1977Q6.imo1977_q6_nat"],  # 8 steps; 2 of 2 proofs fit the rule
    "Imo2020Q2": ["imo2020_q2"],  # 12 steps; 1 of 1 proofs fit the rule
    "Imo1975Q1": ["imo1975_q1"],  # 9 steps; 1 of 1 proofs fit the rule
    "BirthdayProblem": ["Theorems100.birthday_measure"],  # 19 steps; 1 of 3 proofs fit the rule
    "MiuLanguage_Basic": ["example@189"],  # 6 steps; 1 of 7 proofs fit the rule
    "Lattice": ["SemilatticeSup.mk'"],  # 15 steps; 12 of 37 proofs fit the rule
    "GCD": ["Nat.xgcdAux_P"],  # 21 steps; 8 of 25 proofs fit the rule
    "Pigeonhole": ["Finset.exists_mem_exists_mem_inf'_card_lt"],  # 11 steps; 1 of 9 proofs fit the rule
    "Choose_Basic": ["Nat.choose_eq_zero_of_lt"],  # 6 steps; 16 of 44 proofs fit the rule
    "Fib_Basic": ["Nat.fib_lt_fib_succ"],  # 8 steps; 8 of 24 proofs fit the rule
    "Trace": ["Matrix.trace_one"],  # 6 steps; 2 of 21 proofs fit the rule
    "Floor": ["Rat.floor_intCast_div_natCast"],  # 11 steps; 10 of 26 proofs fit the rule
    "Log_Basic": ["Real.le_exp_log"],  # 8 steps; 22 of 74 proofs fit the rule
}

# A third set, taken the same way once the second had been dealt with: twenty files in
# areas neither earlier set has, picked by subject before any was read, and from each the
# first proof Lean accepts that has PICK_MIN to PICK_MAX tactic steps.
FRESH2_FILES = [
    "Archive/Imo/Imo1959Q2.lean",
    "Archive/Imo/Imo2005Q3.lean",
    "Archive/Imo/Imo2011Q3.lean",
    "Archive/Imo/Imo1987Q1.lean",
    "Archive/Wiedijk100Theorems/Konigsberg.lean",
    "Archive/Wiedijk100Theorems/AscendingDescendingSequences.lean",
    "Mathlib/Data/Set/Function.lean",
    "Mathlib/Algebra/Group/Basic.lean",
    "Mathlib/GroupTheory/OrderOfElement.lean",
    "Mathlib/Topology/Order/IntermediateValue.lean",
    "Mathlib/Algebra/Polynomial/Roots.lean",
    "Mathlib/Probability/UniformOn.lean",
    "Mathlib/Data/Finset/Card.lean",
    "Mathlib/Combinatorics/SimpleGraph/DegreeSum.lean",
    "Mathlib/Analysis/MeanInequalities.lean",
    "Mathlib/NumberTheory/Divisors.lean",
    "Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean",
    "Mathlib/Data/Nat/Digits/Lemmas.lean",
    "Mathlib/Data/List/Basic.lean",
    "Mathlib/SetTheory/Cardinal/Finite.lean",
]
FRESH2: dict[str, list[str]] = {  # as `--fresh2 --pick` printed it; two files have no proof that fits
    "Imo1959Q2": ["Imo1959Q2.isGood_iff"],  # 16 steps; 4 of 9 proofs fit the rule
    # Imo2005Q3: none of its 2 accepted tactic proofs has 6 to 30 steps
    "Imo2011Q3": ["imo2011_q3"],  # 25 steps; 1 of 1 proofs fit the rule
    "Imo1987Q1": ["Imo1987Q1.card_fixed_points"],  # 8 steps; 1 of 6 proofs fit the rule
    # Konigsberg: none of its 5 accepted tactic proofs has 6 to 30 steps
    "AscendingDescendingSequences": ["Theorems100.maxIncSequencesTo_lt"],  # 21 steps; 2 of 4 proofs fit the rule
    "Function": ["Set.injOn_union"],  # 7 steps; 10 of 93 proofs fit the rule
    "Group_Basic": ["pow_mul_pow_eq_one"],  # 6 steps; 16 of 179 proofs fit the rule
    "OrderOfElement": ["isOfFinOrder_iff_zpow_eq_one"],  # 9 steps; 42 of 139 proofs fit the rule
    "IntermediateValue": ["IsPreconnected.mem_intervals"],  # 17 steps; 9 of 33 proofs fit the rule
    "Roots": ["Polynomial.roots_mul"],  # 6 steps; 29 of 121 proofs fit the rule
    "UniformOn": ["ProbabilityTheory.uniformOn_apply_finset'"],  # 10 steps; 6 of 22 proofs fit the rule
    "Card": ["Finset.injOn_of_card_image_eq"],  # 9 steps; 14 of 93 proofs fit the rule
    "DegreeSum": ["SimpleGraph.dart_fst_fiber"],  # 8 steps; 7 of 11 proofs fit the rule
    "MeanInequalities": ["Real.geom_mean_le_arith_mean_weighted"],  # 19 steps; 29 of 70 proofs fit the rule
    "Divisors": ["Nat.insert_self_properDivisors"],  # 6 steps; 16 of 94 proofs fit the rule
    "Determinant_Basic": ["Matrix.det_eq_detp_sub_detp"],  # 13 steps; 18 of 59 proofs fit the rule
    "Lemmas": ["Nat.ofDigits_eq_sum_mapIdx"],  # 7 steps; 22 of 51 proofs fit the rule
    "List_Basic": ["List.length_injective_iff"],  # 16 steps; 7 of 140 proofs fit the rule
    "Finite": ["Nat.bijective_iff_injective_and_card"],  # 12 steps; 5 of 52 proofs fit the rule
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


def names_of(files: list[str]) -> dict[str, str]:
    """The name each file goes by here: its stem, with its folder where stems repeat."""
    stems = Counter(Path(rel).stem for rel in files)
    return {rel: (Path(rel).stem if stems[Path(rel).stem] == 1 else f"{Path(rel).parent.name}_{Path(rel).stem}")
            for rel in files}


def chosen(doc, wanted: list[str]) -> list[str]:
    """Ids of the proofs a selection names: by name, or as `name@line` where a file has
    several proofs of one name (its unnamed `example`s)."""
    return [t.id for t in doc.theorems if t.name in wanted or f"{t.name}@{t.start[0]}" in wanted]


def pick() -> None:
    """Print, for each file of the set, the proof the rule selects (traces must exist)."""
    for rel, name in names_of(FILES).items():
        if not (OUT / f"{name}.trace.json").exists():
            print(f"    # {name}: no trace")
            continue
        theorems = load(name).theorems
        shared = {n for n, k in Counter(t.name for t in theorems).items() if k > 1}
        sized = [(f"{t.name}@{t.start[0]}" if t.name in shared else t.name, len(t.root.leaves()))
                 for t in theorems if t.root is not None and t.status == "verified"]
        fits = [(n, k) for n, k in sized if PICK_MIN <= k <= PICK_MAX]
        if fits:
            print(f'    "{name}": ["{fits[0][0]}"],  # {fits[0][1]} steps; {len(fits)} of {len(sized)} proofs fit the rule')
        else:
            print(f"    # {name}: none of its {len(sized)} accepted tactic proofs has {PICK_MIN} to {PICK_MAX} steps")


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
        ids = chosen(doc, wanted)
        if len(ids) != len(wanted):
            print(f"{name}: {len(wanted)} proofs named, {len(ids)} found: {wanted}")
        out = OUT / f"{name}{tag()}.explanations.json"
        print(f"== {name}", flush=True)
        result = explain_document(doc, out, backend, only=ids)
        for tid, error in result["failed"].items():
            print(f"  FAILED {doc.theorem(tid).name}: {error}", flush=True)
        render(doc, result, OUT / f"{name}{tag()}.html")
    print(f"done in {(time.time() - started) / 60:.1f} minutes")
    used = getattr(backend, "cost_note", lambda: "")()  # set PROOFLENS_BACKEND or PROOFLENS_CHECKER to claude
    if used:
        print(f"used: {used}")


# The three sets each take proofs by a rule that favours the first, simple lemmas of a
# file. A random sample of everything else Lean accepted in those files, of any length,
# drawn with a fixed seed so that it can be drawn again.
SAMPLE_SEED, SAMPLE_SIZE = 20261124, 60


def _accepted() -> tuple[list[tuple], dict, set]:
    """Every tactic proof Lean accepted in the three sets of files, as (folder, file, name@line);
    the documents by (folder, file); and the proofs the three sets took, which an auditor has read."""
    global OUT
    every, docs, taken = [], {}, set()
    for folder, files, picked in (("realworld", FILES_FIRST, SELECTION_FIRST), ("fresh", FRESH_FILES, FRESH),
                                  ("fresh2", FRESH2_FILES, FRESH2)):
        OUT = ROOT / "build" / folder
        for rel, name in names_of(files).items():
            doc = docs[folder, name] = load(name)
            done = set(chosen(doc, picked.get(name, [])))
            for t in doc.theorems:
                if t.root is not None and t.status == "verified":
                    every.append((folder, name, f"{t.name}@{t.start[0]}"))
                    if t.id in done:
                        taken.add(every[-1])
    return every, docs, taken


def _drawn(every: list[tuple], taken: set) -> list[tuple]:
    import random

    return sorted(random.Random(SAMPLE_SEED).sample(sorted(p for p in every if p not in taken), SAMPLE_SIZE))


def _as_sources(folder: str, proofs: list[tuple], docs: dict, listing: str) -> list[tuple]:
    """Proofs from all three sets, as `audit_bundles` takes them: (file, [name@line], document, no saved file)."""
    global OUT
    OUT = ROOT / "build" / folder
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / f"{folder}.txt").write_text(listing + "\n" + "\n".join("  ".join(p) for p in proofs) + "\n",
                                      encoding="utf-8")
    print(f"{listing}; listed in {OUT / (folder + '.txt')}")
    by_file: dict[tuple, list[str]] = {}
    for where, name, proof in proofs:
        by_file.setdefault((where, name), []).append(proof)
    return [(name, names, docs[where, name], OUT / "none.json") for (where, name), names in by_file.items()]


def sample_sources() -> list[tuple]:
    every, docs, taken = _accepted()
    drawn = _drawn(every, taken)
    return _as_sources("sample", drawn, docs,
                       f"{SAMPLE_SIZE} of {len(every) - len(taken)} proofs, seed {SAMPLE_SEED}")


def _kinds(thm) -> set[str]:
    """The kinds of tactic step in a proof, as Lean names them."""
    return {n.lean_kind for n in thm.root.walk() if n.kind == "step" and not n.synthetic}


def _covering(every: list[tuple], docs: dict, read: set) -> tuple[list[tuple], int]:
    """For each kind of step that no proof in `read` has, the shortest proof that has it
    (rarest kinds first; a proof taken for one kind counts for all it has); and how many kinds."""
    kinds, size = {}, {}
    for folder, name, proof in every:
        thm = docs[folder, name].theorems[chosen_index(docs[folder, name], proof)]
        kinds[folder, name, proof] = _kinds(thm)
        size[folder, name, proof] = len(thm.root.leaves())
    seen = set().union(*(kinds[p] for p in read))
    having: dict[str, list[tuple]] = {}
    for p in every:
        for k in kinds[p] - seen:
            having.setdefault(k, []).append(p)
    picked: list[tuple] = []
    for kind in sorted(having, key=lambda k: (len(having[k]), k)):
        if any(kind in kinds[p] for p in picked):
            continue
        picked.append(min(having[kind], key=lambda p: (size[p], p)))
    return sorted(picked), len(having)


def cover_sources() -> list[tuple]:
    """Every round on unseen proofs found its false lines in a kind of step the reading had
    not been checked on. So: one proof for every kind of step that no audited proof has."""
    every, docs, taken = _accepted()
    picked, kinds = _covering(every, docs, taken | set(_drawn(every, taken)))
    return _as_sources("cover", picked, docs,
                       f"{len(picked)} proofs for the {kinds} kinds of step no audited proof has")


SAMPLE2_SEED = 20261125


def sample2_sources() -> list[tuple]:
    """A second random sample, drawn after every fix so far, from the proofs that neither the
    three sets, nor the first sample, nor the proofs taken for their kinds of step have used:
    to see whether a round on unseen proofs comes back with nothing false."""
    import random

    every, docs, taken = _accepted()
    first = set(_drawn(every, taken))
    read = taken | first | set(_covering(every, docs, taken | first)[0])
    pool = sorted(p for p in every if p not in read)
    drawn = sorted(random.Random(SAMPLE2_SEED).sample(pool, SAMPLE_SIZE))
    return _as_sources("sample2", drawn, docs,
                       f"{SAMPLE_SIZE} of {len(pool)} proofs, seed {SAMPLE2_SEED}")


def chosen_index(doc, proof: str) -> int:
    return next(i for i, t in enumerate(doc.theorems) if f"{t.name}@{t.start[0]}" == proof)


def audit_bundles(per_bundle: int = 5) -> None:
    """Write what an auditor needs for the proofs in SELECTION: Lean's raw goals around
    every step (no computed effect lines), then the texts to check against them."""
    from prooflens.explain import AUDIENCES

    sources = cover_sources() if SAMPLE_RUN == "cover" else sample2_sources() if SAMPLE_RUN == "second" \
        else sample_sources() if SAMPLE_RUN else [
        (name, wanted, load(name), OUT / f"{name}{tag()}.explanations.json")
        for name, wanted in SELECTION.items()]
    for stem in () if FRESH_RUN else ("Basics", "MathlibBasics"):  # the sample files: every proof explained in them
        trace = json.loads((ROOT / "build" / f"{stem}.trace.json").read_text(encoding="utf-8"))
        doc = build_document(trace, (ROOT / "examples" / f"{stem}.lean").read_text(encoding="utf-8"))
        sources.append((stem, None, doc, ROOT / "build" / f"{stem}{tag()}.explanations.json"))
    blocks, sample_blocks = [], []
    for name, wanted, doc, saved_path in sources:
        saved = {}
        if saved_path.exists():
            saved = json.loads(saved_path.read_text(encoding="utf-8"))["theorems"]
        ids = chosen(doc, wanted) if wanted is not None else None
        for thm in doc.theorems:
            if (thm.id not in ids) if ids is not None else (thm.id not in saved):
                continue
            if tag() and thm.id not in saved:
                continue  # a run kept beside the usual one: only what it has sentences for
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
                    if n.states:
                        out.append(f"    Lean elaborated the relation this link states as: {n.states}")
                    continue
                runs = n.runs if len(n.runs) > 1 else [(n.goals_before, n.goals_after)]
                # Every run where there are few; of many, the first six and the last, so that
                # a line about "the last run's result" can be checked against the record.
                shown = set(range(len(runs))) if len(runs) <= 10 else {*range(6), len(runs) - 1}
                for r, (before, after) in enumerate(runs, 1):
                    if r - 1 not in shown:
                        continue
                    if len(runs) > 1:
                        out.append(f"    RUN {r} of {len(runs)} (Lean ran this step several times: once per goal, or again on what the run before left):")
                    for label, goals in (("ALL PENDING GOALS BEFORE", before), ("ALL PENDING GOALS AFTER", after)):
                        out.append(f"    {label}:" + ("" if goals else " none"))
                        for g in goals:
                            out.append("      goal " + g["id"] + (f" (case {g['tag']})" if g.get("tag") else "")
                                       + ("  [Lean: the target is not a proposition; an object is asked for]"
                                          if g.get("isProp") is False else ""))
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
                        for item in sub.get(aud, []):  # a reading not written yet has nothing to audit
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
    if not FRESH_RUN:
        path = folder / "samples.txt"
        path.write_text("\n".join(sample_blocks), encoding="utf-8")
        print(path, f"{path.stat().st_size // 1024} KB, {len(sample_blocks)} proofs")
    for i in range(0, len(blocks), per_bundle):
        path = folder / f"bundle_{i // per_bundle + 1}.txt"
        path.write_text("\n".join(blocks[i:i + per_bundle]), encoding="utf-8")
        print(path, f"{path.stat().st_size // 1024} KB, {len(blocks[i:i + per_bundle])} proofs")


FRESH_RUN = False
SAMPLE_RUN = False
FILES_FIRST, SELECTION_FIRST = FILES, SELECTION  # the first set, whatever set a run is about


def main() -> None:
    global FILES, SELECTION, OUT, FRESH_RUN, SAMPLE_RUN
    if "--sample" in sys.argv or "--cover" in sys.argv or "--sample2" in sys.argv:
        FRESH_RUN = True  # no sample files; proofs from all three sets
        SAMPLE_RUN = "cover" if "--cover" in sys.argv else "second" if "--sample2" in sys.argv else True
        return audit_bundles(per_bundle=12 if SAMPLE_RUN == "cover" else 15)
    if "--fresh" in sys.argv:
        FILES, SELECTION, OUT, FRESH_RUN = FRESH_FILES, FRESH, ROOT / "build" / "fresh", True
    if "--fresh2" in sys.argv:
        FILES, SELECTION, OUT, FRESH_RUN = FRESH2_FILES, FRESH2, ROOT / "build" / "fresh2", True
    if "--pick" in sys.argv:
        return pick()
    if "--explain" in sys.argv:
        return explain_selection()
    if "--bundle" in sys.argv:
        return audit_bundles()
    reuse = "--reuse" in sys.argv  # keep the traces already there; only rebuild the readings
    wanted = [a for a in sys.argv[1:] if not a.startswith("--")]
    names = names_of(FILES)
    source_root = mathlib_dir() / ".lake" / "packages" / "mathlib"
    OUT.mkdir(parents=True, exist_ok=True)
    kinds: Counter = Counter()
    totals: Counter = Counter()
    print(f"{'file':<28}{'sec':>5}{'proofs':>8}{'ok':>5}{'term':>6}{'error':>7}{'sorry':>7}{'steps':>7}{'parts':>7}")
    for rel in FILES:
        name = names[rel]  # several files are called Basic.lean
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
