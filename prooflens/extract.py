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
import time
from dataclasses import dataclass
from pathlib import Path

from . import safely, stopping
from .ahead import Ahead

BUNDLED_LEAN_DIR = Path(__file__).resolve().parent.parent / "lean"
EXTRACTOR_SOURCES = ("Main.lean", "lakefile.toml")
# In the packaged app: the extractor, compiled already for the Lean version the app was made with.
SHIPPED = BUNDLED_LEAN_DIR / "compiled"
BUILT_FROM = "built-from.txt"  # beside the compiled extractor: a mark of its source and of itself
UNFINISHED = "prooflens-unfinished.txt"  # there while something is being built or unpacked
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
    return (built / "Mathlib.olean").exists() and not (mathlib_dir() / UNFINISHED).exists()


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    # A program started before Lean was installed will not have it on PATH yet.
    fallback = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan") / "bin" / "lake.exe"
    if fallback.exists():
        return str(fallback)
    raise ExtractError(
        "Lean was not found on this computer, and without it no proof can be checked. Press \"Install Lean\" "
        "on ProofLens's opening screen (or see the README), then open the file again."
    )


def _lake_env() -> tuple[str, dict]:
    lake = find_lake()
    env = dict(os.environ)
    env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
    return lake, env


def _workspace_state(workspace: Path, lake: str, env: dict) -> str:
    """Everything the answer of `lake env` in a workspace of ours depends on, in one hash."""
    parts = [str(workspace).lower(), lake.lower()]
    parts += [f"{k}={v}" for k, v in sorted(env.items()) if k.upper().startswith(("LEAN", "LAKE", "ELAN"))]
    packages = workspace / ".lake" / "packages"
    files = [workspace / n for n in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    files += sorted(packages.glob("*/.git/HEAD")) + sorted(packages.glob("*/lakefile.*"))
    files.append(Path(env.get("ELAN_HOME") or Path.home() / ".elan") / "settings.toml")
    for file in files:
        parts += [str(file).lower(), hashlib.sha256(file.read_bytes()).hexdigest() if file.exists() else "-"]
    return hashlib.sha256("\n".join(parts).encode("utf-8")).hexdigest()


def _workspace_env(workspace: Path, lake: str, env: dict, should_stop=None) -> tuple[dict, str] | None:
    """The environment `lake env` gives a program in a workspace of ours, and the state of the
    workspace it goes with. Lake looks at every package with git for it, which takes from 5 to 10
    seconds and gives the same until something there changes, so the answer is kept.
    None if it cannot be had so: then `lake env` is to run the program itself."""
    path = env.get("PATH")
    if not path:
        return None
    state, kept = _workspace_state(workspace, lake, env), app_data_dir() / "lean-env.json"
    try:
        known = json.loads(safely.read_bytes(kept).decode("utf-8"))
    except (OSError, ValueError):
        known = {}
    known = known if isinstance(known, dict) else {}
    found = known.get(state)
    if not (isinstance(found, dict) and all(isinstance(v, str) for v in found.values())
            and Path(found.get("LEAN_SYSROOT") or "-", "bin", "lean.exe").exists()):
        proc = stopping.run([lake, "env"], should_stop, cwd=workspace, env=env, creationflags=_NO_WINDOW)
        found = dict(line.split("=", 1) for line in proc.stdout.splitlines() if "=" in line)
        if (proc.returncode != 0 or not found.get("PATH", "").endswith(path) or not found.get("LEAN_PATH")
                or not Path(found.get("LEAN_SYSROOT") or "-", "bin", "lean.exe").exists()):
            return None
        found = {k: v for k, v in found.items() if v}
        found["PATH"] = found["PATH"][:-len(path)]  # what comes after it is this computer's own, and may change
        if _workspace_state(workspace, lake, env) != state:
            return None  # Lake has just put something right there
        newest = dict([*known.items()][-7:])
        try:
            safely.write_text(kept, json.dumps({**newest, state: found}, indent=1), last=False)
        except OSError:
            pass  # asked again the next time
    return {**env, **found, "PATH": found["PATH"] + path}, state


# ---------------------------------------------------------------------------
# Which environment does a file need?
# ---------------------------------------------------------------------------

# What may stand before the last import of a file: blanks, comments (`/-! ... -/` is none), `module`, `import ...`.
_TOP_RE = re.compile(r"[\s\ufeff]+|--[^\n]*|/-(?![-!])|(module\b|prelude\b|"
                     r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(?:«[^»\n]*»|[\w.'])+)")


def _top_of(source: str) -> list[str]:
    """`module` and the imports at the top of a file. Further down, "import cycle" is text of a comment."""
    found, at = [], 0
    while m := _TOP_RE.match(source, at):
        at = m.end()
        if m[1]:
            found.append(" ".join(m[1].split()))
        depth = int(m[0] == "/-")  # comments may stand inside each other
        while depth and (mark := re.compile("/-|-/").search(source, at)):
            depth += 1 if mark[0] == "/-" else -1
            at = mark.end()
        if depth:
            break
    return found


def imports_of(source: str) -> list[str]:
    return [said.split(" ", 1)[1].removeprefix("all ") for said in (re.sub(r"^(?:(?:public|private|meta) )+", "", s) for s in _top_of(source))
            if said.startswith("import ")]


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
            safely.write_bytes(target, source.read_bytes())  # also picks up a newer app version
    pin = work / "lean-toolchain"
    if not pin.exists() or pin.read_text(encoding="utf-8", errors="replace").strip() != toolchain:
        safely.write_text(pin, toolchain + "\n")
    return work


def _extractor_exe(toolchain: str) -> Path:
    return extractor_dir(toolchain) / ".lake" / "build" / "bin" / "prooflens-extract.exe"


def _source_mark(folder: Path) -> str:
    return hashlib.sha256(b"".join((folder / name).read_bytes() for name in EXTRACTOR_SOURCES)).hexdigest()


def _built_mark(exe: Path, folder: Path, source: Path | None = None) -> str:
    manifest = folder / "lake-manifest.json"  # Lake reads it at every run
    made = exe.read_bytes() + (manifest.read_bytes() if manifest.exists() else b"")
    return _source_mark(source or folder) + " " + hashlib.sha256(made).hexdigest()


def extractor_is_built(toolchain: str = DEFAULT_TOOLCHAIN) -> bool:
    """Whether the extractor is there, compiled from the source this version came with, and
    still what was compiled: a computer that loses power can leave a file of the right length
    with nothing in it."""
    exe = _extractor_exe(toolchain)
    try:
        return (exe.parent / BUILT_FROM).read_text(encoding="utf-8") == _built_mark(exe, extractor_dir(toolchain))
    except (OSError, ValueError):
        return False


def _clear_build(folder: Path) -> None:
    """Remove what was compiled in our own folder of the extractor, and nothing else."""
    build = folder / ".lake" / "build"
    end = time.monotonic() + 10
    while build.exists():
        shutil.rmtree(build, ignore_errors=True)
        if build.exists() and time.monotonic() > end:
            raise ExtractError(
                f"ProofLens has to prepare its Lean reader again, but another program is using the files in {build}. "
                "Close other ProofLens windows, or restart the computer, and open the file again.")
        time.sleep(0.2 if build.exists() else 0)
    if folder != BUNDLED_LEAN_DIR:
        (folder / "lake-manifest.json").unlink(missing_ok=True)  # Lake writes it again


_COMPILE_ERROR = re.compile(r"error:\s*(?:\S*[\\/])?Main\.lean:\d+:\d+", re.I)


def _not_built(toolchain: str, said: str) -> str:
    """What to tell the user when the extractor could not be compiled even from a clean start."""
    version = toolchain.split(":")[-1]
    if toolchain != DEFAULT_TOOLCHAIN and _COMPILE_ERROR.search(said):
        return (f"ProofLens's Lean reader does not compile with Lean {version}, the version this file's project uses. "
                f"ProofLens was written for Lean {DEFAULT_TOOLCHAIN.split(':')[-1]} and may not support this version yet.\n{said}")
    return (f"ProofLens could not prepare its Lean reader for Lean {version}. It started afresh and Lean stopped again. "
            "A Lean version that is not on this computer yet has to be downloaded first, which needs the internet; "
            f"the disk may also be full. Open the file again to try once more. Lean said:\n{said}")


def _take_shipped(toolchain: str, folder: Path, exe: Path, lake: str, env: dict, should_stop=None) -> bool:
    """Use the compiled extractor the app came with, which saves the two minutes of compiling it
    here. Only for the very source and Lean version it was compiled from, and if it runs."""
    shipped = SHIPPED / exe.name
    try:
        if toolchain != DEFAULT_TOOLCHAIN or folder == BUNDLED_LEAN_DIR or (
                (SHIPPED / BUILT_FROM).read_text(encoding="utf-8") != _built_mark(shipped, SHIPPED, folder)):
            return False
    except (OSError, ValueError):
        return False
    _clear_build(folder)
    unfinished = folder / ".lake" / UNFINISHED
    safely.write_text(unfinished, "Being put in place. If ProofLens is not running, this was cut short.\n")
    safely.write_bytes(folder / "lake-manifest.json", (SHIPPED / "lake-manifest.json").read_bytes())
    exe.parent.mkdir(parents=True, exist_ok=True)
    safely.write_bytes(exe, shipped.read_bytes())
    found = _workspace_env(folder, lake, env, should_stop)
    try:
        # Without arguments it says how it is used, and ends with 2.
        works = found is not None and stopping.run([str(exe)], should_stop, cwd=folder, env=found[0],
                                                   creationflags=_NO_WINDOW).returncode == 2
    except OSError:
        works = False
    if works:
        safely.write_text(exe.parent / BUILT_FROM, _built_mark(exe, folder))
        unfinished.unlink(missing_ok=True)
    return works  # if not, `unfinished` has it cleared away and compiled


def build_extractor(toolchain: str, should_stop=None) -> Path:
    """Compile the extractor for `toolchain` if needed. A build that was cut short, by the app
    being ended or the computer going down, is begun again from nothing: what it left may be
    half-written, and Lean does not always notice."""
    lake, env = _lake_env()
    exe = _extractor_exe(toolchain)
    if extractor_is_built(toolchain):
        return exe
    folder = extractor_dir(toolchain)
    with safely.alone(folder / ".lake" / "prooflens.lock", should_stop):  # another window may be at it
        if extractor_is_built(toolchain):
            return exe
        if _take_shipped(toolchain, folder, exe, lake, env, should_stop):
            return exe
        unfinished, mark = folder / ".lake" / UNFINISHED, exe.parent / BUILT_FROM
        # Cut short, or finished once and no longer the same: nothing there can be relied on.
        if unfinished.exists() or (mark.exists() and mark.read_bytes()[:64] == _source_mark(folder).encode()):
            _clear_build(folder)
        for last in (False, True):
            clean = not (folder / ".lake" / "build").exists()
            safely.write_text(unfinished, "Being compiled. If ProofLens is not running, this was cut short.\n")
            proc = stopping.run([lake, "build"], should_stop, cwd=folder, env=env, creationflags=_NO_WINDOW)
            if proc.returncode == 0 and exe.exists():
                break
            if clean or last:
                raise ExtractError(_not_built(toolchain, (proc.stderr.strip() or proc.stdout.strip())[-2000:]))
            _clear_build(folder)
        safely.write_text(mark, _built_mark(exe, folder))
        unfinished.unlink(missing_ok=True)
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


def library_mark(env: LeanEnv) -> str:
    """Which compiled files the library consists of now: their names, sizes and times, in one hash.
    Its version does not say: a library compiled again in its folder may prove something else, and
    a Lean that had loaded it before still answered by the old one. For all of Mathlib, 55,000
    files, this takes a quarter of a second."""
    if env.kind != "mathlib":
        return ""
    seen, folders = [], [str(p) for p in (env.root / ".lake" / "packages").glob("*/.lake/build/lib")]
    while folders:
        try:
            with os.scandir(folders.pop()) as entries:
                for entry in entries:
                    if entry.is_dir():
                        folders.append(entry.path)
                    elif ".olean" in entry.name:
                        s = entry.stat()
                        seen.append(f"{entry.path}|{s.st_size}|{s.st_mtime_ns}|{s.st_ctime_ns}")
        except OSError:
            seen.append("changing")  # it is being compiled just now
    return hashlib.sha256("\n".join(sorted(seen)).encode("utf-8", "replace")).hexdigest()


def _checked_with(lean_file: Path, env: LeanEnv, library: str) -> str | None:
    """Everything Lean's reading of a file depends on, in one hash: the file, the Lean version,
    the library and the extractor. None for a file of a project, whose other modules may
    change without the file changing."""
    if env.kind == "project":
        return None
    parts = [str(lean_file).lower().encode("utf-8"), lean_file.read_bytes(), env.describe().encode("utf-8"), library.encode("utf-8"),
             *((BUNDLED_LEAN_DIR / name).read_bytes() for name in EXTRACTOR_SOURCES)]
    manifest = env.root / "lake-manifest.json" if env.root else None
    if manifest is not None:
        parts.append(manifest.read_bytes() if manifest.exists() else b"")
    return hashlib.sha256(b"".join(hashlib.sha256(p).digest() for p in parts)).hexdigest()


def _gone(lean_file: Path) -> ExtractError:
    return ExtractError(f"The file is no longer there: {lean_file}. It was moved, renamed or deleted. "
                        "Open it from where it is now.")


def source_read(lean_file: Path, trace: dict) -> str | None:
    """The text of the file, if it is still the text Lean read for `trace`; else None. Lean's
    record points into the text by line and place: beside another text it would be nonsense."""
    try:
        raw = lean_file.read_bytes()
    except FileNotFoundError:
        raise _gone(lean_file) from None
    if trace.get("sourceHash", "") != hashlib.sha256(raw).hexdigest():
        return None
    return raw.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")


def check(lean_file: Path, trace_path: Path, env: LeanEnv | None = None, should_stop=None,
          reuse: bool = False, ahead: Ahead | None = None) -> tuple[dict, str]:
    """Lean's record of a file and the text it belongs to. A file that is saved anew while Lean
    reads it is read again."""
    for _ in range(3):
        trace = extract(lean_file, trace_path, env, should_stop, reuse, ahead)
        text = source_read(lean_file.resolve(), trace)
        if text is not None:
            return trace, text
    raise ExtractError("The file was changed each time while Lean was reading it, so what Lean said does not belong to "
                       "what is in it now. Save it, let it rest, and open it again.")


def extract(lean_file: Path, trace_path: Path, env: LeanEnv | None = None, should_stop=None,
            reuse: bool = False, ahead: Ahead | None = None) -> dict:
    """Elaborate `lean_file` with Lean and write its trace to `trace_path`. Raises
    stopping.Stopped, and ends Lean, as soon as `should_stop` says so. With `reuse`, a trace
    already at `trace_path` is returned if nothing it depends on has changed since: loading
    Mathlib alone takes Lean the better part of a minute. `ahead` may have a Lean waiting that
    has loaded it already."""
    lean_file = lean_file.resolve()
    trace_path = trace_path.resolve()
    if not lean_file.exists():
        raise _gone(lean_file)
    trace_path.parent.mkdir(parents=True, exist_ok=True)
    env = env or resolve_env(lean_file)
    library = library_mark(env)
    checked, before = _checked_with(lean_file, env, library), hashlib.sha256(lean_file.read_bytes()).hexdigest()
    if reuse and checked and trace_path.exists():
        try:
            saved = json.loads(trace_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            saved = {}  # cut short while it was written: have Lean read the file again
        if isinstance(saved, dict) and saved.get("checkedWith") == checked:
            return {**saved, "sourceHash": before}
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
            safely.write_text(setup_path, setup, last=False)
            command.append(str(setup_path))
        found = None  # Lake may have to build or fetch something there: let it
    else:
        found = _workspace_env(workspace, lake, process_env, should_stop)
        if found is not None:
            command, process_env = command[2:], found[0]
    waiting = None
    if ahead is not None and env.kind == "mathlib" and found is not None:
        waiting = ahead.take(_ahead_key(header_of(lean_file), env, exe, found[1], library))
    if waiting is None or not waiting.read(lean_file, trace_path, should_stop):
        waiting = None
        proc = stopping.run(command, should_stop, cwd=workspace, env=process_env, creationflags=_NO_WINDOW)
        if proc.returncode != 0:
            if not lean_file.exists():
                raise _gone(lean_file)
            raise ExtractError(_broken_off(proc.returncode, proc.stderr.strip() or proc.stdout.strip()))
    if not lean_file.exists():
        raise _gone(lean_file)
    trace = json.loads(trace_path.read_text(encoding="utf-8"))
    if trace.get("importError"):
        unread = _UNREAD.search(trace["importError"])
        if unread and Path(unread[1]).is_file():
            raise ExtractError(f"Lean could not load a file that is there: {unread[1]}. {SHORT_OF_MEMORY} If it happens "
                               "again with memory free, that file may be damaged.")
        raise ExtractError("Lean could not load what this file imports, so nothing in it can be "
                           # Lean goes on with every folder it searched.
                           f"checked:\n{trace['importError'].split(chr(10) + chr(10) + 'No directory')[0]}")
    trace["environment"] = env.describe()
    after = hashlib.sha256(lean_file.read_bytes()).hexdigest()
    trace["sourceHash"] = after if after == before else ""  # "": which of the two Lean saw is not known
    if waiting is None:
        library = library_mark(env)  # it was loaded just now, and not before `library` was looked at
    if checked and checked == _checked_with(lean_file, env, library):  # nothing changed while Lean was reading it
        trace["checkedWith"] = checked
    safely.write_text(trace_path, json.dumps(trace, ensure_ascii=False), last=False)
    return trace


SHORT_OF_MEMORY = ("Most likely this computer was short of memory: with Mathlib, Lean needs about 8 GB. Close other "
                   "programs, or another ProofLens window, and open the file again.")
_UNREAD = re.compile(r"failed to read file '([^']+)'")


def _broken_off(code: int, said: str) -> str:
    """What to tell the user when Lean ended without having read the file to its end."""
    if "bad_alloc" in said or "out of memory" in said.lower():
        return f"Lean ran out of memory, so the file was not checked. {SHORT_OF_MEMORY}"
    return ("Lean broke off before it had read the whole file, so nothing in it was checked. Open the file again; if it "
            "happens each time, something in this file is too much for Lean, or memory is short."
            f"\nLean said: {said or f'nothing (it ended with code {code & 0xFFFFFFFF:#x})'}")


def header_of(lean_file: Path) -> str:
    """The imports of a file, on one line, for a Lean to load ahead. Lean compares them with the
    file's own before it uses what it loaded, so nothing depends on this being right."""
    source = lean_file.read_text(encoding="utf-8", errors="replace")
    return " ".join(said for said in _top_of(source) if said != "prelude")  # after `module` it sees less of what it imports


def _ahead_key(header: str, env: LeanEnv, exe: Path, state: str, library: str) -> tuple:
    return header, env.describe(), str(exe).lower(), hashlib.sha256(exe.read_bytes()).hexdigest(), state, library


def _lean_is_here(toolchain: str) -> bool:
    """Whether this Lean version is on the computer. If it is not, elan downloads it as soon as
    anything asks for it, which is for a file someone has opened and not for the background."""
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan") / "toolchains"
    return not home.exists() or (home / toolchain.replace("/", "--").replace(":", "---")).exists()


def load_ahead(ahead: Ahead, header: str = "import Mathlib") -> bool:
    """Have Lean load Mathlib for a file still to come. Whether it is at it."""
    if not header or not mathlib_ready():
        return False
    env = LeanEnv("mathlib", mathlib_dir(), _toolchain_of(mathlib_dir()))
    if not _lean_is_here(env.toolchain):
        return False
    exe, library = build_extractor(env.toolchain), library_mark(env)  # looked at before it is loaded
    found = _workspace_env(env.root, *_lake_env())
    return found is not None and ahead.start(_ahead_key(header, env, exe, found[1], library), [str(exe), "--wait"],
                                             cwd=env.root, env=found[0], creationflags=_NO_WINDOW)


# ---------------------------------------------------------------------------
# Downloading Mathlib
# ---------------------------------------------------------------------------

def _run_streaming(command: list[str], cwd: Path, env: dict, report, should_stop=None) -> int:
    """Run a long command, passing each line (or progress update) it prints to `report`."""
    proc = stopping.start(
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


def _fetch_mathlib(root: Path, lake: str, env: dict, report, should_stop, was_there: bool) -> None:
    lakefile = root / "lakefile.toml"
    if not lakefile.exists() or lakefile.read_text(encoding="utf-8") != MATHLIB_LAKEFILE:
        safely.write_text(lakefile, MATHLIB_LAKEFILE)
    if not (root / "lean-toolchain").exists():
        safely.write_text(root / "lean-toolchain", DEFAULT_TOOLCHAIN + "\n")
    steps = [
        ("Fetching Mathlib's source…", [lake, "update"]),
        ("Downloading Mathlib's prebuilt files…", [lake, "exe", "cache", "get"]),
    ]
    # Mathlib's files are unpacked one by one: until the last is there, none is to be relied on.
    if not was_there:  # a Mathlib that works stays in use if looking for a newer copy fails
        safely.write_text(root / UNFINISHED, "Being downloaded. If ProofLens is not running, this was cut short.\n")
    for title, command in steps:
        report(title)
        if _run_streaming(command, root, env, report, should_stop) != 0:
            raise ExtractError(f"downloading Mathlib failed during: {' '.join(command[1:])}")
    (root / UNFINISHED).unlink(missing_ok=True)


def setup_mathlib(report=lambda line: None, should_stop=None) -> Path:
    """Download Mathlib and its prebuilt files into `mathlib_dir()`. Safe to run again:
    it continues an interrupted download and does nothing once everything is there."""
    root = mathlib_dir()
    root.mkdir(parents=True, exist_ok=True)
    lake, env = _lake_env()
    was_there = mathlib_ready()
    with safely.alone(root / "prooflens.lock", should_stop):  # another window may be downloading it
        if was_there or not mathlib_ready():
            _fetch_mathlib(root, lake, env, report, should_stop, was_there)
    if not mathlib_ready():
        raise ExtractError("Mathlib was downloaded but its compiled files are missing.")
    return root
