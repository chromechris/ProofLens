# PyInstaller recipe for the ProofLens desktop app. Build with packaging\build.ps1.
from pathlib import Path

root = Path(SPECPATH).parent
package = root / "prooflens"

datas = [
    (str(package / "viewer.html"), "prooflens"),
    (str(package / "app.html"), "prooflens"),
    (str(package / "vendor"), "prooflens/vendor"),
    # The extractor ships as Lean source; the app builds it once with the user's Lean.
    *[(str(root / "lean" / name), "lean") for name in ("Main.lean", "lakefile.toml", "lean-toolchain")],
]

a = Analysis(
    [str(root / "packaging" / "prooflens_app.py")],
    pathex=[str(root)],
    datas=datas,
    # The Claude client is only used where the user has chosen Claude for the summaries.
    excludes=["pytest", "tkinter"],
)
pyz = PYZ(a.pure)
exe = EXE(pyz, a.scripts, [], exclude_binaries=True, name="ProofLens", console=False,
          icon=str(root / "packaging" / "ProofLens.ico"))
coll = COLLECT(exe, a.binaries, a.datas, name="ProofLens")
