"""The license texts that go with the app: its own, and those of what it is built from. Lean's
belong to the compiled reader. (KaTeX's lies beside KaTeX, in prooflens/vendor/katex.)"""
from __future__ import annotations

import sys
from importlib import metadata
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLS = {"pip", "pytest", "pluggy", "iniconfig", "pefile", "altgraph", "pywin32-ctypes", "packaging", "tomli", "exceptiongroup",
         "pygments", "colorama", "pyinstaller-hooks-contrib"}  # used for making the app, and not in it


def datas() -> list[tuple[str, str]]:
    """(file, folder in the app) for PyInstaller."""
    sys.path.insert(0, str(ROOT))
    from prooflens import extract, firstrun

    lean = firstrun.lean_bin().parent / "toolchains" / extract.DEFAULT_TOOLCHAIN.replace("/", "--").replace(":", "---")
    found = [(ROOT / "LICENSE", "licenses/ProofLens"), (Path(sys.base_prefix) / "LICENSE.txt", "licenses/Python"),
             (lean / "LICENSE", "licenses/Lean"), (lean / "LICENSES", "licenses/Lean")]
    for package in metadata.distributions():
        name = package.metadata["Name"]
        if name.lower() in TOOLS:
            continue
        for file in package.files or []:
            if file.name.upper().startswith(("LICENSE", "LICENCE", "COPYING", "NOTICE")) and ".dist-info" in str(file):
                found.append((Path(package.locate_file(file)), f"licenses/{name}"))
    missing = [str(file) for file, _ in found if not file.is_file()]
    if missing:
        raise SystemExit("License texts are missing: " + ", ".join(missing))
    return [(str(file), folder) for file, folder in found]
