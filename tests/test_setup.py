"""The setup program: what it finds installed, and that a working ProofLens is there at every
moment of replacing it. Everything goes into a temporary folder, with an entry of its own name in
the registry; the window is built but never shown, and its buttons are pressed for it."""
import gc
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import uuid
import zipfile
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "packaging"))
import setup_app
from setup_app import SetupFailed, install, installed, is_install, standing

import prooflens

pytestmark = pytest.mark.skipif(sys.platform != "win32", reason="the setup program is for Windows")
OURS = prooflens.__version__


@pytest.fixture
def pc(tmp_path, monkeypatch):
    """A computer of its own: folders for programs and shortcuts, and an entry nobody else has."""
    import winreg
    package = tmp_path / "ProofLens-win64.zip"
    with zipfile.ZipFile(package, "w") as archive:
        archive.writestr("ProofLens.exe", "the program")
        archive.writestr("_internal/prooflens/app.html", "<html>")
    monkeypatch.setattr(setup_app, "payload", lambda: package)
    places = setup_app.places_in(tmp_path / "It's a PC")  # a quote in the path must not break the scripts
    places.key += "-" + uuid.uuid4().hex[:8]
    monkeypatch.setattr(setup_app, "usual_places", lambda: places)
    yield places
    try:
        winreg.DeleteKey(winreg.HKEY_CURRENT_USER, places.key)
    except OSError:
        pass


def put(pc, monkeypatch, version, folder=None):
    """Have `version` installed."""
    with monkeypatch.context() as m:
        m.setattr(setup_app, "VERSION", version)
        exe = install(folder, places=pc, replace_newer=True)[0]
    exe.write_text(f"the program {version}")
    return exe.parent


def entry(pc):
    return setup_app._registered(pc)


def link(folder):
    """The program the shortcut in this folder starts: its path is in the file, as Windows writes it."""
    file = folder / "ProofLens.lnk"
    if not file.exists():
        return None
    found = re.findall(r"[A-Z]:\\\\?[^\0:*?\"<>|]+?ProofLens\.exe", file.read_bytes().decode("utf-16-le", "ignore")
                       + file.read_bytes()[1:].decode("utf-16-le", "ignore"))
    return found[0] if found else "?"


def leftovers(folder):
    return [p.name for p in folder.parent.iterdir() if "(being" in p.name]


def test_one_version_number_for_the_app_the_installer_and_the_entry(pc):
    root = Path(prooflens.__file__).parent
    assert setup_app.VERSION == OURS and "__VERSION__" in (root / "app.html").read_text(encoding="utf-8")
    exe, note = install(places=pc)
    assert note == "" and exe == pc.programs / "ProofLens.exe" and exe.read_text() == "the program"
    assert entry(pc) == (pc.programs, OURS) and (pc.programs / "version.txt").read_text().strip() == OURS
    assert link(pc.menu) == link(pc.desktop) == str(exe) and not leftovers(pc.programs)
    install(desktop=False, places=pc)  # and without a shortcut on the desktop this time
    assert link(pc.menu) == str(exe) and not link(pc.desktop)


def test_what_is_installed_is_found_and_compared(pc, monkeypatch, tmp_path):
    assert installed(pc) == [] and standing([]) == "none"
    folder = put(pc, monkeypatch, "1.0.0", tmp_path / "Elsewhere" / "PL")
    (folder / "version.txt").unlink()  # as versions before 1.1.0 left it
    (found,) = installed(pc)
    assert (found.folder, found.version, standing([found])) == (folder, "1.0.0", "older")
    for version, kind in ((OURS, "same"), (OURS + ".0", "same"), ("1.0.9", "older"), ("1.10", "newer"), ("99.0", "newer")):
        (folder / "version.txt").write_text(version)
        assert standing(installed(pc)) == kind, version
    (folder / "version.txt").write_bytes(b"\0\0\0")  # damaged: the entry knows
    assert installed(pc)[0].version == "1.0.0"
    shutil.rmtree(folder)
    assert installed(pc) == []  # an entry whose folder is gone


def test_an_older_version_is_replaced_where_it_is(pc, monkeypatch, tmp_path):
    folder = put(pc, monkeypatch, "1.0.0", tmp_path / "Elsewhere" / "PL")
    (folder / "_internal" / "old.dll").write_text("from the version before")
    (folder / "my notes.txt").write_text("the user's")
    assert setup_app.main(["--quiet"]) == 0
    assert installed(pc) == [setup_app.Copy(folder, OURS)] and entry(pc) == (folder, OURS)
    assert not (folder / "_internal" / "old.dll").exists() and (folder / "my notes.txt").read_text() == "the user's"
    assert not leftovers(folder) and not pc.programs.exists()


def test_every_earlier_copy_goes(pc, monkeypatch, tmp_path):
    usual, other = put(pc, monkeypatch, "1.0.0"), tmp_path / "Elsewhere" / "PL"
    shutil.copytree(usual, other)
    setup_app.register(other, pc)
    assert {c.folder for c in installed(pc)} == {usual, other}
    exe, note = install(tmp_path / "Third", places=pc)
    assert note == "" and not usual.exists() and not other.exists()
    assert entry(pc) == (exe.parent, OURS) and link(pc.menu) == link(pc.desktop) == str(exe)


def test_a_copy_for_trying_out_leaves_the_installed_one_alone(pc, monkeypatch, tmp_path):
    folder = put(pc, monkeypatch, "99.0")
    assert setup_app.main(["--quiet", "--dir", str(tmp_path / "beside"), "--no-shortcuts", "--no-register"]) == 0
    assert is_install(tmp_path / "beside") and installed(pc) == [setup_app.Copy(folder, "99.0")]
    assert link(pc.menu) == str(folder / "ProofLens.exe")


def test_a_newer_version_is_not_replaced_unasked(pc, monkeypatch, capsys):
    folder = put(pc, monkeypatch, "99.0")
    assert setup_app.main(["--quiet"]) == 1
    said = capsys.readouterr().err
    assert "99.0, which is newer than this setup program" in said and "Nothing was changed" in said
    assert (folder / "ProofLens.exe").read_text() == "the program 99.0"
    install(places=pc, replace_newer=True)
    assert installed(pc)[0].version == OURS


def test_a_folder_with_something_else_is_neither_filled_nor_removed(pc, tmp_path):
    other = tmp_path / "Documents"
    other.mkdir()
    (other / "thesis.tex").write_text("years of work")
    with pytest.raises(SetupFailed, match="something other than ProofLens"):
        install(other, places=pc)
    (other / "ProofLens.exe").write_text("a copy of the program alone does not make the folder ours")
    setup_app.register(other, pc)
    assert installed(pc) == []
    with pytest.raises(SetupFailed, match="no ProofLens in"):
        setup_app.uninstall(other, pc)
    with pytest.raises(SetupFailed, match="something other than ProofLens"):
        install(other, places=pc)
    assert sorted(p.name for p in other.iterdir()) == ["ProofLens.exe", "thesis.tex"]


@pytest.mark.parametrize("step", ["payload", "unpack", "check", "first rename", "second rename"])
def test_a_failure_on_the_way_leaves_the_version_that_was_there(pc, monkeypatch, step):
    folder = put(pc, monkeypatch, "1.0.0")
    real = os.rename

    def fails(*args, **more):
        raise OSError(28, "No space left on device")

    if step == "payload":
        damaged = setup_app.payload()
        raw = damaged.read_bytes()
        damaged.write_bytes(raw.replace(b"the program", b"the prOgram"))  # the checksum is that of the right one
    elif step == "unpack":
        monkeypatch.setattr(setup_app.zipfile.ZipFile, "extractall", fails)
    elif step == "check":
        monkeypatch.setattr(setup_app.os, "fsync", fails)
    else:
        which = "(being replaced)" if step == "first rename" else "ProofLens"
        monkeypatch.setattr(setup_app.os, "rename", lambda a, b: fails() if str(b).endswith(which) and
                            "(being replaced)" not in str(a) else real(a, b))
    with pytest.raises(SetupFailed, match="still there and works"):
        install(places=pc)
    assert (folder / "ProofLens.exe").read_text() == "the program 1.0.0" and not leftovers(folder)
    assert entry(pc) == (folder, "1.0.0") and link(pc.menu) == str(folder / "ProofLens.exe")


@pytest.mark.parametrize("when", ["unpacking", "between"])
def test_after_a_sudden_stop_the_old_version_is_there_and_setup_goes_on(pc, monkeypatch, when):
    folder = put(pc, monkeypatch, "1.0.0")
    half = folder.with_name("ProofLens (being installed)")
    (half / "_internal").mkdir(parents=True)
    (half / "ProofLens.exe").write_text("ha")
    if when == "between":  # the one instant when neither has the name
        os.rename(folder, setup_app._aside(folder))
    assert installed(pc) == [setup_app.Copy(folder, "1.0.0")] and folder.exists()
    install(places=pc)
    assert installed(pc) == [setup_app.Copy(folder, OURS)] and not leftovers(folder)


@pytest.fixture
def running(pc, monkeypatch):
    """ProofLens 1.0.0, open: a real program, since what counts is what Windows allows."""
    folder = put(pc, monkeypatch, "1.0.0")
    exe = folder / "ProofLens.exe"
    shutil.copyfile(Path(os.environ["SystemRoot"]) / "System32" / "PING.EXE", exe)
    proc = subprocess.Popen([str(exe), "-n", "60", "127.0.0.1"], stdout=subprocess.DEVNULL,
                            creationflags=subprocess.CREATE_NO_WINDOW)
    yield folder, proc
    proc.kill()
    proc.wait()


def test_an_open_proof_lens_is_left_alone_until_it_is_closed(pc, running, tmp_path):
    folder, proc = running
    for act in (lambda: install(places=pc), lambda: install(tmp_path / "Third", places=pc),
                lambda: setup_app.uninstall_all(pc), lambda: setup_app.uninstall(folder, pc)):
        with pytest.raises(SetupFailed, match="ProofLens is open"):
            act()
        assert is_install(folder) and (folder / "_internal").is_dir() and entry(pc) == (folder, "1.0.0")
        assert link(pc.menu) == str(folder / "ProofLens.exe") and not leftovers(folder)
    assert not (tmp_path / "Third").exists()
    proc.kill()
    proc.wait()
    install(places=pc)
    assert installed(pc)[0].version == OURS


def test_uninstalling_takes_the_program_and_nothing_else(pc, monkeypatch, tmp_path):
    folder = put(pc, monkeypatch, OURS)
    other = tmp_path / "Second copy"
    shutil.copytree(folder, other)
    setup_app.uninstall(other, pc)  # the shortcuts and the entry are not this copy's
    assert not other.exists() and entry(pc)[0] == folder and link(pc.menu)
    (folder / "my notes.txt").write_text("the user's")
    setup_app.uninstall_all(pc)
    assert [p.name for p in folder.iterdir()] == ["my notes.txt"]
    assert entry(pc) == (None, "") and not link(pc.menu) and not link(pc.desktop)


def test_the_uninstaller_that_installed_apps_starts_works_by_itself(pc, monkeypatch):
    folder = put(pc, monkeypatch, OURS)
    subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", str(folder / "uninstall.ps1"), "-Quiet"],
                   cwd=folder, timeout=60, creationflags=subprocess.CREATE_NO_WINDOW)
    end = time.monotonic() + 40  # it goes on from a copy of itself
    while folder.exists() and time.monotonic() < end:
        time.sleep(0.2)
    assert not folder.exists() and entry(pc) == (None, "") and not link(pc.menu)
    assert not list(Path(tempfile.gettempdir()).glob("prooflens-uninstall-*.ps1"))


def test_two_setup_programs_do_not_work_at_once(pc):
    with setup_app._alone():
        with pytest.raises(SetupFailed, match="Another ProofLens setup"):
            install(places=pc)
    install(places=pc)


# --- the window ----------------------------------------------------------------------------------

@pytest.fixture
def cleared():
    """Clear away the windows that are closed, here in the main thread. The program opens one window; the tests
    open many, and Tcl ends everything when an earlier one is cleared away by the thread that works for a later one."""
    yield gc.collect
    gc.collect()


@pytest.fixture
def show(pc, monkeypatch, cleared):
    """Open the window out of sight, press the buttons named, and say what it showed each time."""
    tk = pytest.importorskip("tkinter")
    from tkinter import ttk

    def every(widget, kind):
        for child in widget.winfo_children():
            if isinstance(child, kind):
                yield child
            yield from every(child, kind)

    class Hidden(tk.Tk):
        presses, seen = [], []

        def __init__(self):
            for again in (True, True, False):
                try:
                    super().__init__()  # Tcl at times cannot read its own files when windows follow quickly
                    break
                except tk.TclError:
                    if not again:
                        raise
                    time.sleep(0.5)
            self.withdraw()

        def there(self):
            return {str(b.cget("text")): b for b in every(self, ttk.Button) if b.winfo_manager()}

        def mainloop(self, n=0):
            for press in [None, *Hidden.presses]:
                if press:
                    self.there()[press].invoke()
                end = time.monotonic() + 60
                while any(str(b.cget("state")) == "disabled" for b in self.there().values()):
                    assert time.monotonic() < end, "the window never came back"
                    self.update()
                    time.sleep(0.01)
                text = "\n".join(str(w.cget("text")) for w in every(self, ttk.Label))
                Hidden.seen.append((text, sorted(self.there())))
            self.destroy()

    try:
        Hidden().destroy()
    except tk.TclError:
        pytest.skip("no display to build a window on")
    monkeypatch.setattr(tk, "Tk", Hidden)

    def go(*presses):
        Hidden.presses, Hidden.seen = presses, []
        cleared()
        assert setup_app.main([]) == 0
        return Hidden.seen
    return go


def test_the_window_installs_where_nothing_is(pc, show):
    (before, buttons), (after, then) = show("Install")
    assert str(pc.programs) in before and buttons == ["Cancel", "Install"]
    assert f"ProofLens {OURS} is installed. You will find it in the Start menu." in after and then == ["Close", "Open ProofLens"]


def test_the_window_says_that_an_older_version_will_be_replaced(pc, show, monkeypatch, tmp_path):
    folder = put(pc, monkeypatch, "1.0.0", tmp_path / "Elsewhere")
    (before, buttons), (after, _) = show("Update")
    assert f"ProofLens 1.0.0 is installed, in\n{folder}" in before and buttons == ["Close", "Update"]
    assert f"It will be uninstalled and replaced by {OURS}." in before and "settings are kept" in before
    assert "is installed. You will find it" in after and installed(pc) == [setup_app.Copy(folder, OURS)]


def test_the_window_offers_to_reinstall_or_uninstall_the_same_version(pc, show, monkeypatch):
    folder = put(pc, monkeypatch, OURS)
    ((before, buttons),) = show()  # closed: nothing is changed
    assert f"ProofLens {OURS} is already installed" in before and "settings are kept" in before
    assert buttons == ["Close", "Reinstall", "Uninstall"]
    assert (folder / "ProofLens.exe").read_text() == f"the program {OURS}"
    show("Reinstall")
    assert (folder / "ProofLens.exe").read_text() == "the program"
    _, (after, then) = show("Uninstall")
    assert "ProofLens was uninstalled." in after and "settings are kept" in after and then == ["Close", "Install"]
    assert not folder.exists() and entry(pc) == (None, "")


def test_the_window_asks_before_it_replaces_a_newer_version(pc, show, monkeypatch):
    put(pc, monkeypatch, "99.0")
    (before, buttons), _ = show(f"Replace with {OURS}")
    assert "newer than this setup program" in before and "Do you want to replace" in before
    assert buttons == ["Close", f"Replace with {OURS}"] and installed(pc)[0].version == OURS


def test_the_window_lets_the_user_try_again_after_closing_proof_lens(pc, show, running, monkeypatch):
    folder, proc = running
    _, (refused, buttons) = show("Update")
    assert "ProofLens is open" in refused and "Close it and try again" in refused and buttons == ["Close", "Try again"]
    real = setup_app.install

    def closed_meanwhile(*args, **more):
        try:
            return real(*args, **more)
        finally:
            proc.kill()
            proc.wait()

    monkeypatch.setattr(setup_app, "install", closed_meanwhile)
    _, _, (after, _) = show("Update", "Try again")
    assert "is installed. You will find it" in after and installed(pc) == [setup_app.Copy(folder, OURS)]


# --- the update that ProofLens starts ------------------------------------------------------------

def test_an_update_waits_until_proof_lens_is_closed_and_leaves_shortcuts_as_they_are(pc, running):
    folder, proc = running
    (pc.desktop / "ProofLens.lnk").unlink()  # the user did not want it
    said = []

    def report(line):
        said.append(line)
        if line.startswith("Waiting"):
            assert installed(pc)[0].version == "1.0.0"
            threading.Timer(1, proc.kill).start()

    exe, note = setup_app.update(folder, pc, report=report)
    assert said[0].startswith("Waiting for ProofLens to close") and said[-1] == "Done." and note == ""
    assert installed(pc) == [setup_app.Copy(folder, OURS)] and entry(pc) == (folder, OURS)
    assert link(pc.menu) == str(exe) and not link(pc.desktop) and not leftovers(folder)


def test_an_update_can_be_given_up_while_it_waits(pc, running, tmp_path):
    folder, _ = running
    with pytest.raises(SetupFailed, match="cancelled. Nothing was changed"):
        setup_app.update(folder, pc, given_up=lambda: True)
    assert installed(pc) == [setup_app.Copy(folder, "1.0.0")]
    with pytest.raises(SetupFailed, match="There is no ProofLens in"):
        setup_app.update(tmp_path / "gone", pc)
    assert not (tmp_path / "gone").exists()


def test_an_unregistered_copy_is_updated_and_nothing_else(pc, monkeypatch, tmp_path):
    folder, beside = put(pc, monkeypatch, "1.0.0"), tmp_path / "unpacked"
    (beside / "_internal").mkdir(parents=True)  # the zip, unpacked: no version, no uninstaller
    (beside / "ProofLens.exe").write_text("the program before")
    setup_app.update(beside, pc, registry=False)
    assert (beside / "ProofLens.exe").read_text() == "the program" and (beside / "version.txt").read_text().strip() == OURS
    assert installed(pc) == [setup_app.Copy(folder, "1.0.0")] and entry(pc) == (folder, "1.0.0")
    assert link(pc.menu) == link(pc.desktop) == str(folder / "ProofLens.exe")


@pytest.fixture
def updating(pc, show, monkeypatch, cleared):
    """Run the update as ProofLens starts it, its window out of sight; says what was opened, and what
    the window showed if it stayed."""
    import tkinter as tk
    from tkinter import ttk
    hidden, opened = tk.Tk, []

    def mainloop(self, n=0):
        end = time.monotonic() + 60
        while True:
            assert time.monotonic() < end, "the window never came to an end"
            try:
                self.update()
                there = self.there()
                if "Open ProofLens" in there:
                    frame = self.winfo_children()[0]
                    self.said = "\n".join(str(w.cget("text")) for w in frame.winfo_children() if isinstance(w, ttk.Label))
                    opened.append((self.said, sorted(there)))
                    return self.destroy()
            except tk.TclError:  # closed by itself
                return
            time.sleep(0.01)

    monkeypatch.setattr(hidden, "mainloop", mainloop)
    monkeypatch.setattr(setup_app, "open_app", opened.append)

    def go(folder, *more):
        opened.clear()
        cleared()
        assert setup_app.main(["--update", "--dir", str(folder), *more]) == 0
        return opened
    return go


def test_the_update_window_closes_by_itself_and_opens_the_new_version(pc, updating, running):
    folder, proc = running
    threading.Timer(1.5, proc.kill).start()
    assert updating(folder) == [folder / "ProofLens.exe"]
    assert installed(pc) == [setup_app.Copy(folder, OURS)]


def test_the_update_window_stays_where_something_went_wrong(pc, updating, monkeypatch):
    folder = put(pc, monkeypatch, "99.0")  # updated by another window meanwhile
    ((said, buttons),) = updating(folder)
    assert "99.0, which is newer" in said and "Nothing was changed" in said
    assert buttons == ["Close", "Open ProofLens", "Try again"] and installed(pc)[0].version == "99.0"
