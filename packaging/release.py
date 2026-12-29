"""Publishes what build.ps1 has made as a release on GitHub, where every ProofLens looks for a newer
version as it opens (prooflens/updates.py). Run it from the project's folder:

    .venv\\Scripts\\python packaging\\release.py notes.md             look whether all is as it should be
    .venv\\Scripts\\python packaging\\release.py notes.md --publish   ... and publish

It refuses whatever would lead those copies astray: a version that is not newer, code that is not
on GitHub, a setup program that installs something else than it says, or one made from other code.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from prooflens import __version__ as VERSION, updates  # noqa: E402

SETUP, PACKAGE = ROOT / "dist" / updates.SETUP, ROOT / "dist" / "ProofLens-win64.zip"
CARRIED = {"_internal/prooflens/app.html": "prooflens/app.html", "_internal/prooflens/viewer.html": "prooflens/viewer.html",
           "_internal/lean/Main.lean": "lean/Main.lean", "_internal/licenses/ProofLens/LICENSE": "LICENSE"}


def out(*command: str) -> str:
    done = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    if done.returncode:
        raise SystemExit(f"{' '.join(command[:3])}: {done.stderr.strip()}")
    return done.stdout.strip()


def need(right: bool, otherwise: str) -> None:
    if not right:
        raise SystemExit(otherwise + " Nothing was published.")


def look() -> None:
    need(not out("git", "status", "--porcelain"), "There are changes that are not committed.")
    out("git", "fetch", "--quiet", "origin")
    need(out("git", "rev-parse", "HEAD") == out("git", "rev-parse", "origin/main"), "This commit is not what is on GitHub's main.")
    there = updates.latest()
    need(there is None or updates.newer(VERSION, there.version), f"{there and there.version} is out already, and {VERSION} is not newer.")
    need(SETUP.is_file() and PACKAGE.is_file(), "There is no build in dist: run packaging\\build.ps1.")
    made = min(SETUP.stat().st_mtime, PACKAGE.stat().st_mtime)
    code = [f for f in out("git", "ls-files", "prooflens", "lean", "packaging").splitlines() if not f.endswith("release.py")]
    late = [f for f in code if (ROOT / f).stat().st_mtime > made]
    need(not late, f"The build is older than {', '.join(late[:3])}: run packaging\\build.ps1.")
    with zipfile.ZipFile(PACKAGE) as archive:
        for inside, source in CARRIED.items():
            need(archive.read(inside) == (ROOT / source).read_bytes(), f"The build has another {source}.")
    with tempfile.TemporaryDirectory(prefix="prooflens-release-") as folder:  # what does it really install?
        place = Path(folder) / "ProofLens"
        subprocess.run([str(SETUP), "--quiet", "--dir", str(place), "--no-shortcuts", "--no-register"], check=True, timeout=300)
        installed = (place / "version.txt").read_text(encoding="utf-8").strip()
    need(installed == VERSION, f"The setup program installs {installed}, not {VERSION}.")


def main() -> int:
    parser = argparse.ArgumentParser(description="Publish a release on GitHub.")
    parser.add_argument("notes", type=Path, help="a Markdown file: what is new")
    parser.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    need(args.notes.is_file() and args.notes.read_text(encoding="utf-8").strip() != "", "There are no notes on what is new.")
    look()
    sha256 = hashlib.sha256(SETUP.read_bytes()).hexdigest()
    print(f"ProofLens {VERSION} is ready to be published.\n{SETUP.name}: {SETUP.stat().st_size} bytes, SHA-256 {sha256}")
    if not args.publish:
        return 0
    # Out of sight until both files are there and whole: a copy that looks meanwhile sees the version before.
    out("gh", "release", "create", f"v{VERSION}", str(SETUP), str(PACKAGE), "--repo", updates.REPOSITORY, "--draft",
        "--target", out("git", "rev-parse", "HEAD"), "--title", f"ProofLens {VERSION}", "--notes-file", str(args.notes.resolve()))
    assets = json.loads(out("gh", "release", "view", f"v{VERSION}", "--repo", updates.REPOSITORY, "--json", "assets"))["assets"]
    digest = next((a.get("digest") for a in assets if a["name"] == SETUP.name), None)
    if digest != f"sha256:{sha256}":
        raise SystemExit(f"GitHub has {digest} for the setup program. The release was left as a draft: look at it there.")
    out("gh", "release", "edit", f"v{VERSION}", "--repo", updates.REPOSITORY, "--draft=false", "--latest")
    found = updates.latest()
    if found is None or found.version != VERSION or found.sha256 != sha256:
        raise SystemExit(f"Published, but ProofLens does not see it yet: {found}. Look again in a minute.")
    print(f"Published: {found.page}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
