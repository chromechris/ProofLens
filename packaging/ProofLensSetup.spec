# PyInstaller recipe for ProofLens-Setup.exe, the installer: one file that carries the app
# (dist\\ProofLens-win64.zip, made by build.ps1 from dist\\ProofLens) and puts it in place.
from pathlib import Path

root = Path(SPECPATH).parent
icon = str(root / "packaging" / "ProofLens.ico")

a = Analysis(
    [str(root / "packaging" / "setup_app.py")],
    pathex=[str(root)],  # for the version number, in prooflens/__init__.py
    datas=[(str(root / "dist" / "ProofLens-win64.zip"), "."), (icon, ".")],
    excludes=["anthropic", "pytest", "webview"],
)
pyz = PYZ(a.pure)
exe = EXE(pyz, a.scripts, a.binaries, a.datas, [], name="ProofLens-Setup", console=False, icon=icon)
