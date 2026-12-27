"""Compiles the Lean reader and lays it out for the app to carry, in lean\\.lake\\compiled (used by
build.ps1). Without it every computer would compile the reader anew after each update."""
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from prooflens import extract  # noqa: E402

source, out = extract.BUNDLED_LEAN_DIR, ROOT / "lean" / ".lake" / "compiled"
exe = extract.build_extractor(extract.DEFAULT_TOOLCHAIN)
shutil.rmtree(out, ignore_errors=True)
out.mkdir(parents=True)
shutil.copyfile(exe, out / exe.name)
shutil.copyfile(source / "lake-manifest.json", out / "lake-manifest.json")
(out / extract.BUILT_FROM).write_text(extract._built_mark(out / exe.name, out, source), encoding="utf-8")
print(f"Lean reader for {extract.DEFAULT_TOOLCHAIN}: {out}")
