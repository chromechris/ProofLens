"""Checks how ProofLens decides which Lean environment a file needs. No Lean is run."""
import pytest

from prooflens import extract
from prooflens.extract import DEFAULT_TOOLCHAIN, MathlibNeeded, imports_of, resolve_env


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def test_imports_are_read_from_the_header():
    source = "import Mathlib.Data.Real.Basic\npublic import Std.Data.HashMap\nimport all Foo\n\ntheorem t : True := trivial\n"
    assert imports_of(source) == ["Mathlib.Data.Real.Basic", "Std.Data.HashMap", "Foo"]
    assert imports_of("theorem t : True := trivial  -- import nothing\n") == []


def test_loose_file_with_core_imports_needs_nothing(tmp_path):
    for header in ("", "import Std\nimport Lean.Elab\n"):
        env = resolve_env(write(tmp_path / "A.lean", header + "theorem t : True := trivial\n"))
        assert (env.kind, env.root, env.toolchain) == ("core", None, DEFAULT_TOOLCHAIN)


def test_loose_file_importing_mathlib_asks_for_the_download(tmp_path, monkeypatch):
    monkeypatch.setattr(extract, "mathlib_dir", lambda: tmp_path / "no-mathlib-here")
    file = write(tmp_path / "A.lean", "import Mathlib.Tactic\n")
    with pytest.raises(MathlibNeeded, match="Mathlib.Tactic"):
        resolve_env(file)


def test_loose_file_uses_downloaded_mathlib(tmp_path, monkeypatch):
    home = tmp_path / "mathlib"
    write(home / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean", "")
    write(home / "lean-toolchain", "leanprover/lean4:v9.9.9\n")
    monkeypatch.setattr(extract, "mathlib_dir", lambda: home)
    env = resolve_env(write(tmp_path / "A.lean", "import Mathlib\n"))
    assert (env.kind, env.root, env.toolchain) == ("mathlib", home, "leanprover/lean4:v9.9.9")


def test_file_in_a_lake_project_uses_that_project(tmp_path, monkeypatch):
    monkeypatch.setattr(extract, "mathlib_dir", lambda: tmp_path / "no-mathlib-here")
    project = tmp_path / "MyProject"
    write(project / "lakefile.toml", 'name = "my"\n')
    write(project / "lean-toolchain", "leanprover/lean4:v4.30.0\n")
    file = write(project / "My" / "Deep" / "File.lean", "import Mathlib\nimport My.Other\n")
    env = resolve_env(file)
    # The project's own packages and Lean version win; no download is asked for.
    assert (env.kind, env.root, env.toolchain) == ("project", project, "leanprover/lean4:v4.30.0")
    assert env.describe() == "project MyProject, Lean v4.30.0"


def test_file_inside_a_downloaded_package_is_checked_as_part_of_the_outer_project(tmp_path):
    project = tmp_path / "MyProject"
    write(project / "lakefile.toml", 'name = "my"\n')
    package = project / ".lake" / "packages" / "mathlib"
    write(package / "lakefile.lean", "-- mathlib's own lakefile\n")
    file = write(package / "Archive" / "Imo" / "Imo1964Q1.lean", "import Mathlib.Tactic\n")
    # The package's own folder has no packages; the project around it does.
    assert resolve_env(file).root == project


def test_each_lean_version_gets_its_own_extractor_build(tmp_path, monkeypatch):
    monkeypatch.setattr(extract, "app_data_dir", lambda: tmp_path)
    other = extract.extractor_dir("leanprover/lean4:v4.30.0")
    assert other != extract.extractor_dir(DEFAULT_TOOLCHAIN)
    assert (other / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.30.0"
    assert (other / "Main.lean").read_text(encoding="utf-8") == (extract.BUNDLED_LEAN_DIR / "Main.lean").read_text(encoding="utf-8")
