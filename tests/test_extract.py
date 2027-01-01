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


def test_words_of_a_comment_are_no_import():
    """Mathlib's file on bases of vector spaces could not be opened: it "imports cycle."."""
    top = "/-\nCopyright /- import Nobody -/\nimport Nothing\n-/\nmodule -- import None\n\npublic meta import Mathlib.Algebra.Group.Basic\n"
    text = "\n/-!\nWe state these results in a separate file to avoid an\nimport cycle.\n-/\n\ntheorem t : True := trivial\nimport Late\n"
    assert imports_of(top + text) == ["Mathlib.Algebra.Group.Basic"]
    assert imports_of(text) == [] and imports_of("/- never closed\nimport A\n") == []
    assert imports_of("\ufeffprelude\nimport «My file».B import C\n") == ["«My file».B", "C"]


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


class Ran:
    """Stands in for stopping.run: answers `lake setup-file` as told, and writes a trace
    for the extractor."""

    def __init__(self, setup=(0, '{"name": "My.File", "options": {"autoImplicit": false}}', ""), trace=None):
        self.setup, self.trace, self.commands = setup, trace or {"messages": []}, []

    def __call__(self, command, should_stop=None, **kwargs):
        import json
        import types
        from pathlib import Path

        self.commands.append([str(c) for c in command])
        if "setup-file" in command:
            code, out, err = self.setup
            return types.SimpleNamespace(returncode=code, stdout=out, stderr=err)
        Path(command[4]).write_text(json.dumps(self.trace), encoding="utf-8")  # lake env exe FILE TRACE
        return types.SimpleNamespace(returncode=0, stdout="", stderr="")


def in_project(tmp_path, monkeypatch, ran):
    monkeypatch.setattr(extract, "build_extractor", lambda toolchain, should_stop=None: tmp_path / "extractor.exe")
    monkeypatch.setattr(extract, "_lake_env", lambda: ("lake", {}))
    monkeypatch.setattr(extract.stopping, "run", ran)
    write(tmp_path / "Proj" / "lakefile.toml", 'name = "proj"\n')
    return write(tmp_path / "Proj" / "My" / "File.lean", "import My.Other\n")


def test_file_in_a_project_is_checked_with_what_lake_says_about_it(tmp_path, monkeypatch):
    ran = Ran()
    file = in_project(tmp_path, monkeypatch, ran)
    trace = extract.extract(file, tmp_path / "out" / "File.trace.json")
    assert trace["environment"].startswith("project Proj")
    asked, checked = ran.commands
    assert asked == ["lake", "--no-build", "setup-file", str(file)]  # nothing is built on the way
    setup = tmp_path / "out" / "File.setup.json"
    assert checked[-1] == str(setup) and '"autoImplicit": false' in setup.read_text(encoding="utf-8")


def test_loose_file_is_checked_without_asking_lake_about_it(tmp_path, monkeypatch):
    ran = Ran()
    in_project(tmp_path, monkeypatch, ran)
    loose = write(tmp_path / "Loose.lean", "theorem t : True := trivial\n")
    extract.extract(loose, tmp_path / "out" / "Loose.trace.json")
    assert len(ran.commands) == 1 and ran.commands[0][-1].endswith("Loose.trace.json")


def test_project_with_unbuilt_imports_is_not_read_against_stale_files(tmp_path, monkeypatch):
    log = "✖ [2/4] Building My.Other\nerror: target is out-of-date and needs to be rebuilt\n"
    ran = Ran(setup=(3, "", log))
    file = in_project(tmp_path, monkeypatch, ran)
    with pytest.raises(extract.BuildNeeded, match=r"\(My\.Other\)\. Run `lake build` in ") as failed:
        extract.extract(file, tmp_path / "out" / "File.trace.json")
    assert "cache get" not in str(failed.value) and len(ran.commands) == 1  # the extractor never ran

    many = "".join(f"✖ [{i}/9] Building Mathlib.M{i}\n" for i in range(5))
    ran.setup = (3, many, "error: target is out-of-date and needs to be rebuilt\n")
    with pytest.raises(extract.BuildNeeded, match=r"Mathlib\.M0, Mathlib\.M1, Mathlib\.M2 and 2 more") as failed:
        extract.extract(file, tmp_path / "out" / "File.trace.json")
    assert "lake exe cache get" in str(failed.value)  # or Mathlib would be compiled from source


def test_lake_that_cannot_describe_the_file_is_not_fatal(tmp_path, monkeypatch):
    ran = Ran(setup=(1, "", "error: unknown command 'setup-file'"))
    file = in_project(tmp_path, monkeypatch, ran)
    extract.extract(file, tmp_path / "out" / "File.trace.json")
    assert ran.commands[1][-1].endswith("File.trace.json")  # checked as before, without a setup


def test_failed_import_is_reported_as_such_and_not_as_what_follows_from_it(tmp_path, monkeypatch):
    ran = Ran(trace={"importError": "object file 'Other.olean' of module My.Other does not exist",
                     "messages": [{"severity": "error", "line": 3, "col": 0, "text": "Unknown constant `OfNat`"}]})
    file = in_project(tmp_path, monkeypatch, ran)
    with pytest.raises(extract.ExtractError, match="could not load what this file imports.*\n.*My.Other does not exist"):
        extract.extract(file, tmp_path / "out" / "File.trace.json")


def test_command_line_keeps_same_named_files_of_a_project_apart(tmp_path):
    from prooflens.__main__ import output_name

    write(tmp_path / "Proj" / "lakefile.toml", 'name = "proj"\n')
    one = write(tmp_path / "Proj" / "Algebra" / "Basic.lean", "")
    two = write(tmp_path / "Proj" / "Order" / "Basic.lean", "")
    assert (output_name(one), output_name(two)) == ("Proj.Algebra.Basic", "Proj.Order.Basic")
    assert output_name(write(tmp_path / "Loose" / "Basic.lean", "")) == "Basic"  # as before


def test_unchanged_file_is_not_checked_twice_and_a_changed_one_is(tmp_path, monkeypatch):
    ran = Ran()
    in_project(tmp_path, monkeypatch, ran)
    home = tmp_path / "mathlib"
    write(home / "lean-toolchain", "leanprover/lean4:v4.36.0")
    write(home / "lake-manifest.json", "{}")
    file, trace = write(tmp_path / "Loose.lean", "import Mathlib\n"), tmp_path / "out" / "trace.json"
    env = extract.LeanEnv("mathlib", home, "leanprover/lean4:v4.36.0")

    def times_lean_ran(**how):
        before = len(ran.commands)
        extract.extract(file, trace, env, **how)
        return len(ran.commands) - before

    assert times_lean_ran(reuse=True) == 1  # nothing to reuse yet
    assert times_lean_ran(reuse=True) == 0
    assert times_lean_ran() == 1  # not asked to reuse: Lean reads it again
    write(file, "import Mathlib\n-- changed\n")
    assert times_lean_ran(reuse=True) == 1
    write(home / "lake-manifest.json", '{"rev": "another"}')  # another Mathlib
    assert times_lean_ran(reuse=True) == 1
    trace.write_text('{"messages": [', encoding="utf-8")  # cut short
    assert times_lean_ran(reuse=True) == 1

    # A file of a project: what it imports from the project may have changed.
    env = extract.LeanEnv("project", tmp_path / "Proj", "leanprover/lean4:v4.36.0")
    assert times_lean_ran(reuse=True) == times_lean_ran(reuse=True) == 2  # Lake is asked, and Lean runs


def test_a_file_that_needs_other_files_is_not_offered_mathlib(tmp_path, monkeypatch):
    monkeypatch.setenv("PROOFLENS_MATHLIB_DIR", str(tmp_path / "none"))
    file = tmp_path / "Part.lean"
    file.write_text("module\n\npublic import Mathlib.Data.Nat.Basic\npublic import Archive.Statement\n", encoding="utf-8")
    with pytest.raises(extract.ExtractError, match="Archive.Statement, which is neither part of Lean nor of Mathlib") as e:
        extract.resolve_env(file)
    assert not isinstance(e.value, extract.MathlibNeeded)
    # A package that is there beside Mathlib counts as part of it.
    built = tmp_path / "none/.lake/packages/other/.lake/build/lib/lean"
    built.mkdir(parents=True)
    (built / "Archive.olean").write_bytes(b"")
    with pytest.raises(extract.MathlibNeeded):
        extract.resolve_env(file)


def test_an_extractor_compiled_from_an_older_source_is_not_ready(tmp_path, monkeypatch):
    for name in extract.EXTRACTOR_SOURCES:
        (tmp_path / name).write_text("new", encoding="utf-8")
    exe = tmp_path / ".lake/build/bin/prooflens-extract.exe"
    exe.parent.mkdir(parents=True)
    monkeypatch.setattr(extract, "extractor_dir", lambda toolchain: tmp_path)
    assert not extract.extractor_is_built()
    exe.write_bytes(b"")
    assert not extract.extractor_is_built()  # there, but from which source is not known
    (exe.parent / extract.BUILT_FROM).write_text(extract._built_mark(exe, tmp_path), encoding="utf-8")
    assert extract.extractor_is_built()
    (tmp_path / "Main.lean").write_text("newer", encoding="utf-8")
    assert not extract.extractor_is_built()
