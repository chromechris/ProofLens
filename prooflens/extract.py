"""Run the Lean extractor on a file.

A Lean file is checked inside some environment, and ProofLens picks it from
where the file lives and what it imports:

  - "project": the file sits in a Lake project (a folder with a lakefile). It is
    checked with that project's Lean version and packages, whatever they are.
  - "mathlib": a loose file that imports Mathlib (or anything beyond core Lean).
    It is checked in a Mathlib workspace that ProofLens downloads once.
  - "core":    a loose file using only core Lean. Needs nothing extra.

The extractor is a Lean program, and Lean's compiled files are tied to one
exact Lean version, so there is one build of the extractor per Lean version.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

from . import stopping

BUNDLED_LEAN_DIR = Path(__file__).resolve().parent.parent / "lean"
EXTRACTOR_SOURCES = ("Main.lean", "lakefile.toml")
BUILT_FROM = "built-from.txt"  # beside the compiled extractor: a mark of its source
DEFAULT_TOOLCHAIN = (BUNDLED_LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()

# The Mathlib release built for DEFAULT_TOOLCHAIN. The two must move together.
MATHLIB_REV = "v4.36.0"
MATHLIB_LAKEFILE = f'''name = "prooflens_mathlib"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "{MATHLIB_REV}"
'''

# Modules that ship with Lean itself.
# Mathlib and the packages that are downloaded with it.
MATHLIB_ROOTS = {"Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "ImportGraph",
                 "LeanSearchClient", "Cli"}
CORE_ROOTS = {"Init", "Lean", "Std", "Lake"}

# In the packaged app there is no console; do not flash one for every Lean run.
_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)


class ExtractError(Exception):
    pass


class MathlibNeeded(ExtractError):
    """The file needs Mathlib and ProofLens has not downloaded it yet."""


class BuildNeeded(ExtractError):
    """The file imports modules of its project that are not built, or not up to date."""


@dataclass
class LeanEnv:
    kind: str  # "core" | "project" | "mathlib"
    root: Path | None  # the Lake workspace whose packages the file may import
    toolchain: str  # e.g. "leanprover/lean4:v4.36.0"

    def describe(self) -> str:
        version = self.toolchain.split(":")[-1]
        where = {"core": "core Lean", "mathlib": f"Mathlib {MATHLIB_REV}",
                 "project": f"project {self.root.name}" if self.root else "project"}[self.kind]
        return f"{where}, Lean {version}"


# ---------------------------------------------------------------------------
# Locations
# ---------------------------------------------------------------------------

def app_data_dir() -> Path:
    """Per-user folder for things the app creates (settings, caches, its Lean builds)."""
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    path = Path(base) / "ProofLens"
    path.mkdir(parents=True, exist_ok=True)
    return path


def mathlib_dir() -> Path:
    """Where the downloaded Mathlib lives. It is several gigabytes, so it can be moved:
    set PROOFLENS_MATHLIB_DIR, or "mathlibDir" in the app's settings.json."""
    override = os.environ.get("PROOFLENS_MATHLIB_DIR")
    if not override:
        try:
            settings = json.loads((app_data_dir() / "settings.json").read_text(encoding="utf-8"))
            override = settings.get("mathlibDir")
        except (OSError, ValueError):
            override = None
    return Path(override) if override else app_data_dir() / "mathlib"


def mathlib_ready() -> bool:
    built = mathlib_dir() / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    return (built / "Mathlib.olean").exists()


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    # A program started before Lean was installed will not have it on PATH yet.
    fallback = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan") / "bin" / "lake.exe"
    if fallback.exists():
        return str(fallback)
    raise ExtractError(
        "Lean is not installed (could not find 'lake'). See the README for the install command."
    )


def _lake_env() -> tuple[str, dict]:
    lake = find_lake()
    env = dict(os.environ)
    env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
    return lake, env


# ---------------------------------------------------------------------------
# Which environment does a file need?
# ---------------------------------------------------------------------------

_IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»']+)", re.M)


def imports_of(source: str) -> list[str]:
    return _IMPORT_RE.findall(source)


def find_project(lean_file: Path) -> Path | None:
    """The Lake project containing `lean_file`, if any."""
    for folder in lean_file.resolve().parents:
        if (folder / "lakefile.toml").exists() or (folder / "lakefile.lean").exists():
            # A package downloaded into another project (<project>/.lake/packages/<name>)
            # has no packages of its own there: check its files as part of that project.
            if folder.parent.name == "packages" and folder.parent.parent.name == ".lake":
                continue
            return folder
    return None


def _toolchain_of(folder: Path) -> str:
    try:
        return (folder / "lean-toolchain").read_text(encoding="utf-8").strip() or DEFAULT_TOOLCHAIN
    except OSError:
        return DEFAULT_TOOLCHAIN


def _in_mathlib(root: str) -> bool:
    """Whether modules under the name `root` come with Mathlib, or with a package beside it."""
    built = mathlib_dir() / ".lake"
    return root in MATHLIB_ROOTS or any(
        (lib / f"{root}.olean").exists() or (lib / root).is_dir()
        for lib in [built / "build/lib/lean", *built.glob("packages/*/.lake/build/lib/lean")])


def resolve_env(lean_file: Path) -> LeanEnv:
    project = find_project(lean_file)
    if project is not None:
        return LeanEnv("project", project, _toolchain_of(project))
    source = lean_file.read_text(encoding="utf-8", errors="replace")
    beyond_core = [m for m in imports_of(source) if m.split(".")[0] not in CORE_ROOTS]
    if not beyond_core:
        return LeanEnv("core", None, DEFAULT_TOOLCHAIN)
    # Neither Lean nor Mathlib has it: no download would help, and Lean's own message lists folders.
    elsewhere = [m for m in beyond_core if not _in_mathlib(m.split(".")[0])]
    if elsewhere:
        raise ExtractError(
            f"This file imports {elsewhere[0]}, which is neither part of Lean nor of Mathlib, so Lean cannot "
            "check it here. If it belongs to a Lean project, open the file inside that project's folder (the one "
            "with lakefile.toml or lakefile.lean), where the files it imports are.")
    if not mathlib_ready():
        raise MathlibNeeded(
            f"This file imports {beyond_core[0]}, which is not part of core Lean. "
            "ProofLens has to download Mathlib once before it can check this file.")
    return LeanEnv("mathlib", mathlib_dir(), _toolchain_of(mathlib_dir()))


# ---------------------------------------------------------------------------
# The extractor, built once per Lean version
# ---------------------------------------------------------------------------

def extractor_dir(toolchain: str) -> Path:
    """The Lake project holding the extractor for one Lean version."""
    if toolchain == DEFAULT_TOOLCHAIN and not getattr(sys, "frozen", False):
        return BUNDLED_LEAN_DIR  # a source checkout builds in place
    # Otherwise keep a working copy in the user's data folder: the packaged app
    # ships the source read-only, and each Lean version needs its own build.
    work = app_data_dir() / "extractor" / re.sub(r"[^\w.-]+", "_", toolchain)
    work.mkdir(parents=True, exist_ok=True)
    for name in EXTRACTOR_SOURCES:
        source, target = BUNDLED_LEAN_DIR / name, work / name
        if not target.exists() or target.read_bytes() != source.read_bytes():
            shutil.copyfile(source, target)  # also picks up a newer app version
    pin = work / "lean-toolchain"
    if not pin.exists() or pin.read_text(encoding="utf-8").strip() != toolchain:
        pin.write_text(toolchain + "\n", encoding="utf-8")
    return work


def _extractor_exe(toolchain: str) -> Path:
    return extractor_dir(toolchain) / ".lake" / "build" / "bin" / "prooflens-extract.exe"


def _source_mark(folder: Path) -> str:
    return hashlib.sha256(b"".join((folder / name).read_bytes() for name in EXTRACTOR_SOURCES)).hexdigest()


def extractor_is_built(toolchain: str = DEFAULT_TOOLCHAIN) -> bool:
    """Whether the extractor is there, compiled from the source this version came with."""
    exe = _extractor_exe(toolchain)
    try:
        return exe.exists() and (exe.parent / BUILT_FROM).read_text(encoding="utf-8") == _source_mark(
            extractor_dir(toolchain))
    except OSError:
        return False


def build_extractor(toolchain: str, should_stop=None) -> Path:
    """Compile the extractor for `toolchain` if needed (a no-op when up to date)."""
    lake, env = _lake_env()
    proc = stopping.run([lake, "build"], should_stop, cwd=extractor_dir(toolchain), env=env,
                        creationflags=_NO_WINDOW)
    exe = _extractor_exe(toolchain)
    if proc.returncode != 0 or not exe.exists():
        version = toolchain.split(":")[-1]
        raise ExtractError(
            f"could not build ProofLens's extractor for Lean {version}. ProofLens was written "
            f"for Lean {DEFAULT_TOOLCHAIN.split(':')[-1]} and may not support this version yet.\n"
            + (proc.stderr.strip() or proc.stdout.strip())[-2000:])
    (exe.parent / BUILT_FROM).write_text(_source_mark(extractor_dir(toolchain)), encoding="utf-8")
    return exe


_BUILDING_RE = re.compile(r"Building (\S+)")
MAX_MODULES_NAMED = 3


def project_setup(lean_file: Path, root: Path, lake: str, process_env: dict,
                  should_stop=None) -> str | None:
    """What Lake says a file of the project at `root` is to be checked with: where its
    imports were built, its module name, and the options the project sets (the same
    thing Lake tells an editor). None if this Lake cannot say.

    Nothing is built here. A project can take hours to build (Mathlib without its
    downloaded cache), so if an import is missing or out of date this stops and says so,
    instead of reading the file against stale or absent modules."""
    proc = stopping.run([lake, "--no-build", "setup-file", str(lean_file)], should_stop, cwd=root,
                        env=process_env, creationflags=_NO_WINDOW)
    said = proc.stdout + "\n" + proc.stderr
    stale = list(dict.fromkeys(_BUILDING_RE.findall(said)))
    if proc.returncode != 0 and (stale or "needs to be rebuilt" in said):
        names = ", ".join(stale[:MAX_MODULES_NAMED])
        if len(stale) > MAX_MODULES_NAMED:
            names += f" and {len(stale) - MAX_MODULES_NAMED} more"
        cache = (" If the project uses Mathlib, run `lake exe cache get` before that, so that "
                 "Mathlib is downloaded and not compiled." if any(m.split(".")[0] == "Mathlib" for m in stale) else "")
        raise BuildNeeded(
            "This file imports parts of its project that are not built yet, or that have "
            f"changed since they were built{' (' + names + ')' if names else ''}. Run `lake build` "
            f"in {root} and open the file again.{cache}")
    try:
        setup = json.loads(proc.stdout) if proc.returncode == 0 else None
    except ValueError:
        setup = None
    # Anything else (a Lake too old for this, a broken lakefile): go on without, as for
    # a loose file. Lean will report what it cannot import.
    return proc.stdout if isinstance(setup, dict) else None


def _checked_with(lean_file: Path, env: LeanEnv) -> str | None:
    """Everything Lean's reading of a file depends on, in one hash: the file, the Lean version,
    the library's versions and the extractor. None for a file of a project, whose other
    modules may change without the file changing."""
    if env.kind == "project":
        return None
    parts = [str(lean_file).lower().encode("utf-8"), lean_file.read_bytes(), env.describe().encode("utf-8"),
             *((BUNDLED_LEAN_DIR / name).read_bytes() for name in EXTRACTOR_SOURCES)]
    manifest = env.root / "lake-manifest.json" if env.root else None
    if manifest is not None:
        parts.append(manifest.read_bytes() if manifest.exists() else b"")
    return hashlib.sha256(b"".join(hashlib.sha256(p).digest() for p in parts)).hexdigest()


def extract(lean_file: Path, trace_path: Path, env: LeanEnv | None = None, should_stop=None,
            reuse: bool = False) -> dict:
    """Elaborate `lean_file` with Lean and write its trace to `trace_path`. Raises
    stopping.Stopped, and ends Lean, as soon as `should_stop` says so. With `reuse`, a trace
    already at `trace_path` is returned if nothing it depends on has changed since: loading
    Mathlib alone takes Lean the better part of a minute."""
    lean_file = lean_file.resolve()
    trace_path = trace_path.resolve()
    if not lean_file.exists():
        raise ExtractError(f"no such file: {lean_file}")
    trace_path.parent.mkdir(parents=True, exist_ok=True)
    env = env or resolve_env(lean_file)
    checked = _checked_with(lean_file, env)
    if reuse and checked and trace_path.exists():
        try:
            saved = json.loads(trace_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            saved = {}  # cut short while it was written: have Lean read the file again
        if isinstance(saved, dict) and saved.get("checkedWith") == checked:
            return saved
    exe = build_extractor(env.toolchain, should_stop)
    lake, process_env = _lake_env()
    # `lake env` runs the extractor with the workspace's packages on Lean's search
    # path, and the working folder makes elan select that workspace's Lean version.
    workspace = env.root or extractor_dir(env.toolchain)
    command = [lake, "env", str(exe), str(lean_file), str(trace_path)]
    if env.kind == "project":
        setup = project_setup(lean_file, workspace, lake, process_env, should_stop)
        if setup is not None:
            setup_path = trace_path.with_name(trace_path.name.removesuffix(".trace.json") + ".setup.json")
            setup_path.write_text(setup, encoding="utf-8")
            command.append(str(setup_path))
    proc = stopping.run(command, should_stop, cwd=workspace, env=process_env, creationflags=_NO_WINDOW)
    if proc.returncode != 0:
        raise ExtractError(f"the extractor failed:\n{proc.stderr.strip() or proc.stdout.strip()}")
    trace = json.loads(trace_path.read_text(encoding="utf-8"))
    if trace.get("importError"):
        raise ExtractError("Lean could not load what this file imports, so nothing in it can be "
                           # Lean goes on with every folder it searched.
                           f"checked:\n{trace['importError'].split(chr(10) + chr(10) + 'No directory')[0]}")
    trace["environment"] = env.describe()
    if checked and checked == _checked_with(lean_file, env):  # not edited while Lean was reading it
        trace["checkedWith"] = checked
    trace_path.write_text(json.dumps(trace, ensure_ascii=False), encoding="utf-8")
    return trace


# ---------------------------------------------------------------------------
# Downloading Mathlib
# ---------------------------------------------------------------------------

def _run_streaming(command: list[str], cwd: Path, env: dict, report, should_stop=None) -> int:
    """Run a long command, passing each line (or progress update) it prints to `report`."""
    with stopping.launching():
        proc = subprocess.Popen(
            command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL, creationflags=_NO_WINDOW)
    pending = b""
    with stopping.when_stopped(should_stop, lambda: stopping.end_process(proc)):
        while True:
            chunk = proc.stdout.read1(4096)
            if not chunk:
                break
            *lines, pending = re.split(rb"[\r\n]", pending + chunk)  # \r: in-place progress
            for line in lines:
                text = line.decode("utf-8", errors="replace").strip()
                if text:
                    report(text)
        code = proc.wait()
    if code != 0 and should_stop is not None and should_stop():
        raise stopping.Stopped()
    return code


def setup_mathlib(report=lambda line: None, should_stop=None) -> Path:
    """Download Mathlib and its prebuilt files into `mathlib_dir()`. Safe to run again:
    it continues an interrupted download and does nothing once everything is there."""
    root = mathlib_dir()
    root.mkdir(parents=True, exist_ok=True)
    lake, env = _lake_env()
    lakefile = root / "lakefile.toml"
    if not lakefile.exists() or lakefile.read_text(encoding="utf-8") != MATHLIB_LAKEFILE:
        lakefile.write_text(MATHLIB_LAKEFILE, encoding="utf-8")
    if not (root / "lean-toolchain").exists():
        (root / "lean-toolchain").write_text(DEFAULT_TOOLCHAIN + "\n", encoding="utf-8")
    steps = [
        ("Fetching Mathlib's source…", [lake, "update"]),
        ("Downloading Mathlib's prebuilt files…", [lake, "exe", "cache", "get"]),
    ]
    for title, command in steps:
        report(title)
        if _run_streaming(command, root, env, report, should_stop) != 0:
            raise ExtractError(f"downloading Mathlib failed during: {' '.join(command[1:])}")
    if not mathlib_ready():
        raise ExtractError("Mathlib was downloaded but its compiled files are missing.")
    return root
