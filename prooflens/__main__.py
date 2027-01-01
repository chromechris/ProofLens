"""ProofLens command line.

  python -m prooflens run examples/Basics.lean      extract, explain, render
  python -m prooflens run FILE.lean --reader undergraduate --only THEOREM
                                                    one reading of one proof: the quickest way
  python -m prooflens extract FILE.lean             Lean -> build/FILE.trace.json
  python -m prooflens explain FILE.lean             trace -> build/FILE.explanations.json
  python -m prooflens render FILE.lean              trace (+ explanations) -> build/FILE.html
  python -m prooflens export FILE.lean --as pdf     one reading as a document: pdf, html, tex or md
                                                    (--reader exact needs no model; -o names the file)
  python -m prooflens show FILE.lean                print each part exactly as the model is shown it
  python -m prooflens setup-mathlib                 download Mathlib (once, several GB)

Explanations are written by a local model through Ollama unless you pass
--backend claude (which needs ANTHROPIC_API_KEY).
"""
from __future__ import annotations

import argparse
import difflib
import json
import os
import sys
from pathlib import Path

from .backends import DEFAULT_SPENDING_LIMIT, BackendError, Budget, make_backend, make_summaries
from .explain import AUDIENCES, ExplainError, explain_document, sheet, valid_cached
from .export import FORMATS, ExportError, default_name, export
from .extract import (ExtractError, MathlibNeeded, check, find_project, mathlib_dir, setup_mathlib,
                      source_read)
from .model import build_document
from .render import render

BUILD = Path(__file__).resolve().parent.parent / "build"


def output_name(lean_file: Path) -> str:
    """What the outputs for `lean_file` are called. A loose file gives its own name. A
    file of a Lake project gives the project and its place in it (`demo.Demo.Basic`):
    a project has many files called `Basic.lean`, and they must not share outputs."""
    project = find_project(lean_file)
    if project is None:
        return lean_file.stem
    inside = lean_file.resolve().relative_to(project.resolve()).with_suffix("")
    return ".".join([project.name, *(part for part in inside.parts if part != ".lake")])


def _paths(lean_file: Path) -> dict[str, Path]:
    stem = output_name(lean_file)
    return {
        "trace": BUILD / f"{stem}.trace.json",
        "explanations": BUILD / f"{stem}.explanations.json",
        "html": BUILD / f"{stem}.html",
    }


def _meant(doc, name: str | None) -> str | None:
    """The theorem that `--only NAME` means: by its full name, or by the end of it (`foo` for
    `Bar.foo`) where only one theorem of the file ends so. A name that fits none is an error:
    a run that does nothing must not look like one that is done."""
    names = [t.name for t in doc.theorems] if doc and name else []
    if not name or not doc or name in names or any(name == t.id for t in doc.theorems):
        return name
    ends = sorted({n for n in names if n.endswith("." + name)})
    if len(ends) == 1:
        return ends[0]
    near = ends or difflib.get_close_matches(name, names, 5, 0.5)
    raise ExplainError((f"several theorems of this file are called {name}: " + ", ".join(ends) + ". Give the full name.") if ends else
                       f"this file has no theorem called {name}." + (" Did you mean " + " or ".join(near) + "?" if near else ""))


def _load_doc(lean_file: Path):
    trace_path = _paths(lean_file)["trace"]
    if not trace_path.exists():
        raise ExtractError(f"no trace for {lean_file.name} yet; run 'extract' first")
    trace = json.loads(trace_path.read_text(encoding="utf-8"))
    text = source_read(lean_file, trace) if "sourceHash" in trace else lean_file.read_text(encoding="utf-8")
    if text is None:
        raise ExtractError(f"{lean_file.name} has changed since Lean read it; run 'extract' or 'run' again")
    return build_document(trace, text)


def _summary(doc) -> None:
    for t in doc.theorems:
        steps = len(t.root.leaves()) if t.root else 0
        print(f"  {t.label}: {t.status}, {steps} step(s), {len(t.subproofs())} sub-proof(s)", file=sys.stderr)
        for note in t.rests:
            print(f"    {note['text']}", file=sys.stderr)


def _dollars(text: str) -> float:
    """A spending limit; infinite for 'none'."""
    if text.strip().lower() == "none":
        return float("inf")
    try:
        amount = float(text.strip().lstrip("$"))
    except ValueError:
        amount = 0.0
    if not 0 < amount < float("inf"):
        raise argparse.ArgumentTypeError(f"'{text}' is not an amount in dollars (or 'none')")
    return amount


def main(argv: list[str] | None = None) -> int:
    for stream in (sys.stdout, sys.stderr):  # proofs are full of non-ASCII symbols
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    parser = argparse.ArgumentParser(prog="prooflens", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command",
                        choices=["run", "extract", "explain", "render", "export", "show", "setup-mathlib"])
    parser.add_argument("file", type=Path, nargs="?", help="a .lean file")
    parser.add_argument("--no-explain", action="store_true", help="with 'run': skip the model")
    parser.add_argument("--force", action="store_true", help="re-explain even if nothing changed")
    parser.add_argument("--backend", choices=["ollama", "claude"],
                        help="which model service writes the explanations (default: ollama)")
    parser.add_argument("--model", help="model name for the chosen backend")
    parser.add_argument("--checker", metavar="BACKEND[:MODEL]",
                        help="have another model check the sentences, e.g. 'claude' or "
                             "'claude:claude-sonnet-5-5' beside a local model that writes them")
    parser.add_argument("--summaries", metavar="BACKEND[:MODEL]",
                        help="have another model write and check the summaries ('In short') of longer "
                             "proofs, e.g. 'claude' (paid: about 7 cents a summary). A summary already "
                             "saved is kept, unless --force is given")
    parser.add_argument("--spending-limit", metavar="DOLLARS", type=_dollars,
                        help="the most this run may spend on Claude, all of its uses together; 'none' for "
                             f"no limit. By default ${DEFAULT_SPENDING_LIMIT:.2f} for --summaries, and no limit for "
                             "--backend and --checker. When it is reached the steps are still written")
    parser.add_argument("--only", metavar="THEOREM", help="explain just this theorem (its name, or the end of it if no other ends so)")
    parser.add_argument("--as", dest="kind", choices=list(FORMATS), default="pdf",
                        help="with 'export': the format of the document (default: pdf)")
    parser.add_argument("-o", "--output", type=Path, help="with 'export': the file to write")
    parser.add_argument("--reader", action="append", choices=[*AUDIENCES, "exact"], metavar="READER",
                        help="write only this reading (" + ", ".join(AUDIENCES) + "); may be given "
                             "more than once. One reading takes a third of the time of all three, "
                             "and the others can be added by a later run")
    parser.add_argument("--think", action="store_true",
                        help="experimental: let a local model reason before answering "
                             "(minutes per proof, and can fail on longer proofs)")
    args = parser.parse_args(argv)

    if args.command == "setup-mathlib":
        try:
            print(f"Downloading Mathlib into {mathlib_dir()} (several gigabytes)...", file=sys.stderr)
            setup_mathlib(lambda line: print("  " + line, file=sys.stderr, flush=True))
            print("Mathlib is ready.", file=sys.stderr)
            return 0
        except ExtractError as e:
            print(f"prooflens: {e}", file=sys.stderr)
            return 1
    if args.file is None:
        parser.error("this command needs a .lean file")
    paths = _paths(args.file)
    if args.command != "export" and "exact" in (args.reader or []):
        parser.error("the Exact reading is not written by a model: it is on every page, and 'export' can save it")

    try:
        if args.command in ("run", "extract"):
            print(f"Checking {args.file.name} with Lean...", file=sys.stderr)
            check(args.file, paths["trace"])
        doc = _load_doc(args.file)
        if args.command in ("run", "extract"):
            _summary(doc)

        if args.command == "export":
            reader = (args.reader or [AUDIENCES[0]])[0]
            written = export(doc, valid_cached(doc, paths["explanations"]), reader, args.kind,
                             args.output or BUILD / default_name(doc, reader),
                             katex_dir=Path(__file__).with_name("vendor") / "katex")
            print(f"Wrote {written}", file=sys.stderr)
            return 0

        if args.command == "show":
            for t in doc.theorems:
                for sub in t.subproofs():
                    print(sheet(t, sub, doc.consts).text, end="\n\n" + "=" * 78 + "\n\n")
            return 0

        if args.command == "explain" or (args.command == "run" and not args.no_explain):
            print("Writing explanations...", file=sys.stderr)
            backend = summaries = None
            try:
                only = _meant(doc, args.only)
                # One limit given for the run counts all that is paid for in it.
                given = args.spending_limit
                if given is None and os.environ.get("PROOFLENS_SPENDING_LIMIT"):
                    try:
                        given = _dollars(os.environ["PROOFLENS_SPENDING_LIMIT"])
                    except argparse.ArgumentTypeError as e:
                        raise BackendError(f"PROOFLENS_SPENDING_LIMIT: {e}") from e
                shared = None if given is None else Budget(None if given == float("inf") else given)
                summaries = make_summaries(args.summaries, shared or Budget(DEFAULT_SPENDING_LIMIT))
                backend = make_backend(args.backend, args.model, think=args.think, checker=args.checker,
                                       budget=shared)
                explain_document(doc, paths["explanations"], backend,
                                 force=args.force, only=only, audiences=args.reader, summaries=summaries)
            except (ExplainError, BackendError) as e:
                if args.command == "explain":
                    raise
                print(f"Stopped writing explanations: {e}", file=sys.stderr)
            finally:
                # A paid model: say what the run used, also when it stopped half-way.
                for used in (getattr(b, "cost_note", lambda: "")() for b in (backend, summaries)):
                    if used:
                        print(f"Used: {used}", file=sys.stderr)

        if args.command in ("run", "render"):
            # Only explanations that still match the current proofs are shown.
            render(doc, valid_cached(doc, paths["explanations"]), paths["html"])
            print(f"Wrote {paths['html']}", file=sys.stderr)
        return 0
    except MathlibNeeded as e:
        print(f"prooflens: {e}\nRun:  python -m prooflens setup-mathlib", file=sys.stderr)
        return 1
    except (ExtractError, ExplainError, BackendError, ExportError) as e:
        print(f"prooflens: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
