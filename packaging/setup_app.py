"""ProofLens-Setup.exe: installs the desktop app for the person running it.

It copies the app into the user's own Programs folder, adds a Start-menu shortcut (and one on
the desktop, if wanted) and an entry under "Installed apps" for removing it again. Nothing
needs administrator rights, and nothing outside the user's profile is touched.

A ProofLens that is there already is looked for first, by its entry under "Installed apps" and
in the usual folder. An older one is replaced, where it is; for the same version the window
offers to install it again or to remove it; a newer one is replaced only if the user says so.
What ProofLens saved, in %LOCALAPPDATA%\\ProofLens, is kept in every case.

    ProofLens-Setup.exe                      the window
    ProofLens-Setup.exe --quiet              install without a window (a newer version is refused)
    ProofLens-Setup.exe --quiet --dir D:\\x   ... into another folder
    ProofLens-Setup.exe --quiet --no-shortcuts --no-register   copy the files only: a copy beside
                                             the installed one, which is left alone
    ProofLens-Setup.exe --update --dir D:\\x  what ProofLens itself starts when the user asks it to
                                             update: wait until it is closed, replace it, start
                                             it again (prooflens/updates.py; versions that are out
                                             in the world start it so, so these words must stay)
    ProofLens-Setup.exe --try-in D:\\y       everything (folder, shortcuts, and an entry of another
                                             name) in a folder for trying the setup program out
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

if not getattr(sys, "frozen", False):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from prooflens import __version__ as VERSION  # the one place it is written down

APP = "ProofLens"
PUBLISHER = "ProofLens"
UNINSTALL_KEY = r"Software\Microsoft\Windows\CurrentVersion\Uninstall\ProofLens"
VERSION_FILE = "version.txt"
BEFORE_VERSION_FILES = "1.0.0"  # a copy without that file: every one made before 1.1.0
OURS = ("ProofLens.exe", "_internal", "uninstall.ps1", VERSION_FILE)  # what an installed copy consists of
_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
KEPT = "The explanations ProofLens saved and its settings are kept."

UNINSTALL_SCRIPT = r"""# Removes ProofLens. Saved readings and settings in %LOCALAPPDATA%\ProofLens are kept.
param([string]$Target, [switch]$Quiet)
function Say([string]$text) { if ($Quiet) { Write-Output $text } else { [System.Windows.Forms.MessageBox]::Show($text, 'ProofLens') | Out-Null } }
Add-Type -AssemblyName System.Windows.Forms
[Environment]::CurrentDirectory = $env:TEMP
Set-Location -LiteralPath $env:TEMP
if (-not $Target) {
    # A script cannot delete the folder it is running from: go on from a copy elsewhere.
    $mine = $MyInvocation.MyCommand.Path
    $here = Split-Path -Parent $mine
    $copy = Join-Path $env:TEMP "prooflens-uninstall-$PID.ps1"
    Copy-Item -LiteralPath $mine $copy -Force
    $more = if ($Quiet) { ' -Quiet' } else { '' }
    Start-Process powershell -WindowStyle Hidden -ArgumentList "-NoProfile -ExecutionPolicy Bypass -File `"$copy`" -Target `"$here`"$more"
    exit
}
# That copy has been read by now, and is not needed any more.
if ((Split-Path -Leaf $MyInvocation.MyCommand.Path) -like 'prooflens-uninstall-*.ps1') { Remove-Item -LiteralPath $MyInvocation.MyCommand.Path -ErrorAction SilentlyContinue }
# Only a folder that holds the program is touched, whatever this script was told.
$exe = Join-Path $Target 'ProofLens.exe'
if (-not ((Test-Path -LiteralPath $exe -PathType Leaf) -and ((Test-Path -LiteralPath (Join-Path $Target '_internal')) -or (Test-Path -LiteralPath (Join-Path $Target 'uninstall.ps1'))))) {
    Say "There is no ProofLens in $Target."
    exit 1
}
# Windows does not let a running program be opened for writing.
for ($try = 0; ; $try++) {
    try { [IO.File]::Open($exe, 'Open', 'ReadWrite', 'None').Close(); break }
    catch {
        if ($try -ge 10) { Say 'ProofLens is open. Close it, then remove it again.'; exit 1 }
        Start-Sleep -Milliseconds 200
    }
}
# Shortcuts and the entry under Installed apps go only if they are this copy's: another
# copy of ProofLens may be installed elsewhere.
$shell = New-Object -ComObject WScript.Shell
foreach ($folder in @((@MENU@), (@DESKTOP@))) {
    $link = Join-Path $folder 'ProofLens.lnk'
    if ((Test-Path -LiteralPath $link) -and ($shell.CreateShortcut($link).TargetPath -eq $exe)) { Remove-Item -LiteralPath $link }
}
$key = @KEY@
if ((Test-Path $key) -and ((Get-ItemProperty $key).InstallLocation -eq $Target)) { Remove-Item $key -Recurse }
# The program's own files; anything else that was put into the folder stays.
foreach ($name in @(@OURS@)) {
    $item = Join-Path $Target $name
    if (Test-Path -LiteralPath $item) { Remove-Item -LiteralPath $item -Recurse -Force -ErrorAction SilentlyContinue }
}
$left = @(Get-ChildItem -LiteralPath $Target -Force)
if ($left.Count -eq 0) { Remove-Item -LiteralPath $Target -Force -ErrorAction SilentlyContinue }
elseif ($left | Where-Object { @(@OURS@) -contains $_.Name }) { Say "ProofLens could not be removed completely. What is left is in $Target."; exit 1 }
$more = if ($left.Count) { "`n`nOther files in its folder were left there:`n$Target" } else { '' }
Say "ProofLens was removed.`n`nThe explanations it saved and its settings were kept, in:`n$env:LOCALAPPDATA\ProofLens$more"
"""


class SetupFailed(Exception):
    pass


class NewerThere(SetupFailed):
    """A newer version is installed, and nobody has said that it is to be replaced."""


@dataclass
class Places:
    """Where things go. The folders are Windows's own unless they are given, for the tests."""
    programs: Path
    menu: Path | None = None
    desktop: Path | None = None
    key: str = UNINSTALL_KEY

    def menu_expression(self) -> str:  # Windows is asked where these are: they can be moved
        return _quote(str(self.menu)) if self.menu else "[Environment]::GetFolderPath('Programs')"

    def desktop_expression(self) -> str:
        return _quote(str(self.desktop)) if self.desktop else "[Environment]::GetFolderPath('Desktop')"

    def uninstall_script(self) -> str:
        return (UNINSTALL_SCRIPT.replace("@MENU@", self.menu_expression()).replace("@DESKTOP@", self.desktop_expression())
                .replace("@KEY@", _quote("HKCU:\\" + self.key)).replace("@OURS@", ", ".join(map(_quote, OURS))))


@dataclass
class Copy:
    """A ProofLens that is installed."""
    folder: Path
    version: str


def payload() -> Path:
    """The app, zipped: inside the setup program, or beside this script when run from source."""
    base = Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent.parent / "dist"))
    return base / "ProofLens-win64.zip"


def default_target() -> Path:
    local = os.environ.get("LOCALAPPDATA") or str(Path.home() / "AppData" / "Local")
    return Path(local) / "Programs" / APP


def usual_places() -> Places:
    return Places(default_target())


def places_in(folder: Path) -> Places:
    folder = folder.resolve()
    places = Places(folder / "Programs" / APP, folder / "Start menu", folder / "Desktop", UNINSTALL_KEY + "-trial")
    for made in (places.menu, places.desktop):
        made.mkdir(parents=True, exist_ok=True)
    return places


def _powershell(script: str) -> str:
    done = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", script],
                          capture_output=True, text=True, timeout=120, creationflags=_NO_WINDOW)
    if done.returncode != 0:
        raise SetupFailed((done.stderr or done.stdout).strip()[-400:])
    return done.stdout.strip()


def _quote(text: str) -> str:
    return "'" + text.replace("'", "''") + "'"


# --- what is installed ---------------------------------------------------------------------------

def is_install(folder: Path) -> bool:
    """Whether the folder holds a ProofLens. The uninstaller asks the same."""
    return (folder / "ProofLens.exe").is_file() and ((folder / "_internal").is_dir() or (folder / "uninstall.ps1").is_file())


def _registered(places: Places) -> tuple[Path | None, str]:
    """The folder and the version in the entry under Installed apps."""
    if sys.platform != "win32":
        return None, ""
    import winreg
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, places.key) as key:
            folder = str(winreg.QueryValueEx(key, "InstallLocation")[0])
            try:
                version = str(winreg.QueryValueEx(key, "DisplayVersion")[0])
            except OSError:
                version = ""
    except OSError:
        return None, ""
    folder = Path(folder)
    return (folder if folder.is_absolute() else None), version


def _number(version: str) -> tuple[int, ...]:
    parts = [int(n) for n in re.findall(r"\d+", version)[:4]]
    while parts and parts[-1] == 0:
        parts.pop()  # 1.1 and 1.1.0 are the same
    return tuple(parts)


def _version_of(folder: Path, registered: tuple[Path | None, str]) -> str:
    try:
        said = (folder / VERSION_FILE).read_text(encoding="utf-8").strip()
        if re.fullmatch(r"\d+(\.\d+){1,3}", said):
            return said
    except (OSError, ValueError):
        pass
    if registered[0] is not None and _same(registered[0], folder) and _number(registered[1]):
        return registered[1]
    return BEFORE_VERSION_FILES


def _same(a: Path, b: Path) -> bool:
    return os.path.normcase(a.resolve()) == os.path.normcase(b.resolve())


def _aside(folder: Path) -> Path:
    return folder.with_name(folder.name + " (being replaced)")


def installed(places: Places, target: Path | None = None, registry: bool = True) -> list[Copy]:
    """The copies of ProofLens there are: the registered one first, then in the usual folder,
    and in `target`. Without `registry` only `target` counts."""
    registered = _registered(places) if registry else (None, "")
    folders = [registered[0], places.programs, target] if registry else [target]
    found: list[Copy] = []
    for folder in filter(None, folders):
        # The computer went down in the instant between two steps of a replacement: undo it.
        if not folder.exists() and is_install(_aside(folder)):
            os.rename(_aside(folder), folder)
        if is_install(folder) and not any(_same(folder, c.folder) for c in found):
            found.append(Copy(folder.resolve(), _version_of(folder, registered)))
    return found


def standing(found: list[Copy]) -> str:
    """What is installed, beside what this program installs: "none", "older", "same" or "newer"."""
    if not found:
        return "none"
    there, ours = max(_number(c.version) for c in found), _number(VERSION)
    return "newer" if there > ours else "same" if there == ours else "older"


def _newest(found: list[Copy]) -> Copy:
    return max(found, key=lambda c: _number(c.version))


def _in_use(folder: Path, seconds: float = 2) -> bool:
    """Whether the program in this folder is running: Windows lets a running program be renamed,
    folder and all, but not be opened for writing. A virus scanner may hold it for an instant."""
    end = time.monotonic() + seconds
    while True:
        try:
            with open(folder / "ProofLens.exe", "r+b"):
                return False
        except FileNotFoundError:
            return False
        except OSError:
            if time.monotonic() > end:
                return True
            time.sleep(0.1)


def _open_message(folder: Path) -> str:
    return f"ProofLens is open (the one in {folder}). Close it and try again. Nothing was changed."


# --- shortcuts, the entry, removing --------------------------------------------------------------

def make_shortcuts(target: Path, desktop: bool, places: Places | None = None) -> None:
    """A shortcut to the program in the Start menu and, if wanted, on the desktop. One of ours
    that is on the desktop and not wanted is taken away."""
    places = places or usual_places()
    exe = _quote(str(target / "ProofLens.exe"))
    lines = ["$ErrorActionPreference = 'Stop'", "$shell = New-Object -ComObject WScript.Shell"]
    for place in [places.menu_expression()] + ([places.desktop_expression()] if desktop else []):
        lines += [f"$link = $shell.CreateShortcut((Join-Path ({place}) 'ProofLens.lnk'))",
                  f"$link.TargetPath = {exe}", f"$link.WorkingDirectory = {_quote(str(target))}",
                  f"$link.IconLocation = {exe}",
                  "$link.Description = 'Explain Lean 4 proofs'", "$link.Save()"]
    if not desktop:
        lines += [f"$old = Join-Path ({places.desktop_expression()}) 'ProofLens.lnk'",
                  f"if ((Test-Path -LiteralPath $old) -and ($shell.CreateShortcut($old).TargetPath -eq {exe})) "
                  "{ Remove-Item -LiteralPath $old }"]
    _powershell("; ".join(lines))


def desktop_shortcut_there(places: Places) -> bool:
    folder = places.desktop
    if folder is None and sys.platform == "win32":
        import ctypes
        buffer = ctypes.create_unicode_buffer(300)
        ctypes.windll.shell32.SHGetFolderPathW(None, 0x10, None, 0, buffer)  # the desktop, wherever it is kept
        folder = Path(buffer.value) if buffer.value else None
    return folder is not None and (folder / "ProofLens.lnk").exists()


def register(target: Path, places: Places | None = None) -> None:
    """The entry under Settings > Apps > Installed apps, with its way of removing the app."""
    import winreg

    size_kb = sum(f.stat().st_size for f in target.rglob("*") if f.is_file()) // 1024
    remove = (f'powershell.exe -NoProfile -ExecutionPolicy Bypass -WindowStyle Hidden -File "{target / "uninstall.ps1"}"')
    with winreg.CreateKey(winreg.HKEY_CURRENT_USER, (places or usual_places()).key) as key:
        for name, value in (("DisplayName", APP), ("DisplayVersion", VERSION), ("Publisher", PUBLISHER),
                            ("InstallLocation", str(target)), ("DisplayIcon", str(target / "ProofLens.exe")),
                            ("UninstallString", remove)):
            winreg.SetValueEx(key, name, 0, winreg.REG_SZ, value)
        for name, value in (("EstimatedSize", size_kb), ("NoModify", 1), ("NoRepair", 1)):
            winreg.SetValueEx(key, name, 0, winreg.REG_DWORD, value)


def uninstall(folder: Path, places: Places) -> None:
    """Remove an installed copy, with its shortcuts and its entry, by the script that Installed
    apps uses, in the edition of this version."""
    with tempfile.TemporaryDirectory(prefix="prooflens-setup-", ignore_cleanup_errors=True) as temporary:
        script = Path(temporary) / "uninstall.ps1"
        script.write_text(places.uninstall_script(), encoding="utf-8-sig")
        done = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", str(script),
                               "-Target", str(folder), "-Quiet"],
                              capture_output=True, text=True, timeout=300, creationflags=_NO_WINDOW)
    if done.returncode != 0:
        raise SetupFailed((done.stdout or done.stderr).strip()[-400:] or f"{folder} could not be removed.")


def uninstall_all(places: Places, target: Path | None = None, report=lambda line: None) -> None:
    with _alone():
        found = installed(places, target)
        for copy in found:
            if _in_use(copy.folder):
                raise SetupFailed(_open_message(copy.folder))
        for copy in found:
            report(f"Removing ProofLens {copy.version}…")
            uninstall(copy.folder, places)


# --- installing ----------------------------------------------------------------------------------

@contextmanager
def _alone():
    """One setup program at a time. Windows forgets the name when the program ends."""
    if sys.platform != "win32":
        yield
        return
    import ctypes
    from ctypes import wintypes
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateMutexW.restype = wintypes.HANDLE
    kernel.CreateMutexW.argtypes = [ctypes.c_void_p, wintypes.BOOL, wintypes.LPCWSTR]
    kernel.CloseHandle.argtypes = [wintypes.HANDLE]
    ctypes.set_last_error(0)
    handle = kernel.CreateMutexW(None, False, "ProofLens-Setup")
    taken = ctypes.get_last_error() == 183  # ERROR_ALREADY_EXISTS
    try:
        if taken:
            raise SetupFailed("Another ProofLens setup program is at work. Wait until it is done.")
        yield
    finally:
        if handle:
            kernel.CloseHandle(handle)


def _rename(old: Path, new: Path, seconds: float = 5) -> None:
    """Rename a folder; a virus scanner may be reading what was just put there."""
    end = time.monotonic() + seconds
    while True:
        try:
            return os.rename(old, new)
        except PermissionError:
            if time.monotonic() > end:
                raise
            time.sleep(0.1)


def _unpack(source: Path, folder: Path, places: Places) -> None:
    """Unpack the program and make sure that it is whole, and on the disk: the version that is
    there is given up for it."""
    folder.mkdir(parents=True)
    with zipfile.ZipFile(source) as archive:
        archive.extractall(folder)  # which compares each file with its checksum
        files = [i for i in archive.infolist() if not i.is_dir()]
    (folder / "uninstall.ps1").write_text(places.uninstall_script(), encoding="utf-8-sig")
    (folder / VERSION_FILE).write_text(VERSION + "\n", encoding="utf-8")
    for name, size in [(i.filename, i.file_size) for i in files] + [("uninstall.ps1", None), (VERSION_FILE, None)]:
        with open(folder / name, "r+b") as f:
            os.fsync(f.fileno())
            if size is not None and os.fstat(f.fileno()).st_size != size:
                raise SetupFailed(f"{name} was not copied completely.")
    if not is_install(folder):
        raise SetupFailed("The program was not copied completely.")


def _swap(new: Path, target: Path) -> str:
    """Put the unpacked program in the place of what is at `target`. Returns what is to be said."""
    old = _aside(target)
    if old.exists() and is_install(target):
        shutil.rmtree(old, ignore_errors=True)  # what an earlier replacement could not remove
    if is_install(target):
        _rename(target, old)
        try:
            _rename(new, target)
        except OSError:
            _rename(old, target)
            raise
        for item in old.iterdir():  # not the program's: whoever put it there wants it
            if item.name not in OURS and not (target / item.name).exists():
                os.rename(item, target / item.name)
        if all(item.name in OURS for item in old.iterdir()):
            shutil.rmtree(old, ignore_errors=True)
        return f" Some files of the version before are left in {old}." if old.exists() else ""
    if target.exists():
        target.rmdir()  # empty: looked at before
    _rename(new, target)
    return ""


def choose_target(places: Places) -> Path:
    """Where to install unless told: where ProofLens is, else in the usual folder."""
    found = installed(places)
    return found[0].folder if found else places.programs


def install(target: Path | None = None, desktop: bool = True, shortcuts: bool = True, registry: bool = True,
            report=lambda line: None, places: Places | None = None, replace_newer: bool = False) -> tuple[Path, str]:
    """Put the app in `target` and remove the copies that were installed before. Returns the
    program to start, and what the user should know besides. Until the new copy is there and
    whole the old one stays; without `registry` copies elsewhere are none of our business."""
    source, places = payload(), places or usual_places()
    if not source.is_file():
        raise SetupFailed(f"The setup program is incomplete: {source.name} is missing.")
    with _alone():
        target = (target or choose_target(places)).resolve()
        found = installed(places, target, registry)
        if standing(found) == "newer" and not replace_newer:
            newest = _newest(found)
            raise NewerThere(f"ProofLens {newest.version}, which is newer than this setup program ({VERSION}), is installed "
                             f"in {newest.folder}. Nothing was changed.")
        if target.exists() and not is_install(target) and (not target.is_dir() or any(target.iterdir())):
            raise SetupFailed(f"{target} holds something other than ProofLens. Choose an empty folder.")
        for copy in found:
            if _in_use(copy.folder):
                raise SetupFailed(_open_message(copy.folder))
        new = target.with_name(target.name + " (being installed)")
        try:
            report("Copying the program…")
            shutil.rmtree(new, ignore_errors=True)  # from a setup program that was cut short
            _unpack(source, new, places)
            if any(_same(c.folder, target) for c in found):
                report("Replacing the version installed before…")
                if _in_use(target):  # opened meanwhile
                    raise SetupFailed(_open_message(target))
            note = _swap(new, target)
        except (OSError, zipfile.BadZipFile, EOFError) as e:
            still = " The version installed before is still there and works." if found else ""
            raise SetupFailed(f"ProofLens {VERSION} could not be put in place: {e}.{still}") from e
        finally:
            shutil.rmtree(new, ignore_errors=True)
        # From here on the new version is there. What goes wrong now is told, and does not undo it.
        trouble = []
        for copy in found:
            if not _same(copy.folder, target):
                report(f"Removing ProofLens {copy.version} from {copy.folder}…")
                try:
                    uninstall(copy.folder, places)
                except (SetupFailed, OSError, subprocess.SubprocessError) as e:
                    trouble.append(f"The copy in {copy.folder} could not be removed: {e}")
        try:
            if shortcuts:
                report("Adding ProofLens to the Start menu…")
                make_shortcuts(target, desktop, places)
        except (SetupFailed, OSError, subprocess.SubprocessError) as e:
            trouble.append(f"The shortcuts could not be made: {e}")
        try:
            if registry:
                register(target, places)
        except OSError as e:
            trouble.append(f"The entry under Installed apps could not be made: {e}")
        report("Done.")
        return target / "ProofLens.exe", (note + "".join("\n" + line for line in trouble)).strip()


def update(target: Path, places: Places, registry: bool = True, report=lambda line: None,
           given_up=lambda: False) -> tuple[Path, str]:
    """Replace the copy in `target`, which has started this program and is closing. Shortcuts are
    left as the user has them: there is none on the desktop afterwards if there was none before."""
    if not is_install(target):
        raise SetupFailed(f"There is no ProofLens in {target}. Nothing was changed.")
    report("Waiting for ProofLens to close…")
    began = time.monotonic()
    while _in_use(target, 0.3):
        if given_up():
            raise SetupFailed("The update was cancelled. Nothing was changed.")
        if time.monotonic() - began > 8:
            report("Waiting for ProofLens to close. If another ProofLens window is open, close it too.")
    return install(target, desktop=desktop_shortcut_there(places), shortcuts=registry, registry=registry,
                   report=report, places=places)


def open_app(exe: Path) -> None:
    subprocess.Popen([str(exe)], cwd=str(exe.parent), env={**os.environ, "PYINSTALLER_RESET_ENVIRONMENT": "1"})


# --- the window ----------------------------------------------------------------------------------

def update_window(places: Places, target: Path, registry: bool = True) -> int:
    """The update that ProofLens has started. It needs no answer; the window says what is going
    on, and stays only if something is to be told."""
    import queue
    import threading
    import tkinter as tk
    from tkinter import ttk

    root = tk.Tk()
    root.title("ProofLens Update")
    root.resizable(False, False)
    try:
        root.iconbitmap(default=str(Path(getattr(sys, "_MEIPASS", Path(__file__).parent)) / "ProofLens.ico"))
    except tk.TclError:
        pass
    frame = ttk.Frame(root, padding=22)
    frame.grid()
    ttk.Label(frame, text=f"Updating ProofLens to {VERSION}", font=("Segoe UI", 13, "bold")).grid(sticky="w")
    bar = ttk.Progressbar(frame, mode="indeterminate", length=440)
    bar.grid(sticky="we", pady=(14, 4))
    status = ttk.Label(frame, text="", wraplength=440, justify="left")
    status.grid(sticky="w", pady=(6, 10))
    buttons = ttk.Frame(frame)
    buttons.grid(sticky="e")
    said: queue.Queue = queue.Queue()  # from the thread that works, as in `window`
    given_up = threading.Event()
    state = {"busy": True}

    def work() -> None:
        try:
            said.put(("installed", update(target, places, registry, lambda line: said.put(("status", line)), given_up.is_set)))
        except Exception as e:
            said.put(("failed", str(e) or repr(e)))

    def begin() -> None:
        given_up.clear()
        state["busy"] = True
        again.grid_remove()
        show.grid_remove()
        cancel.config(text="Cancel", state="normal")
        status.config(foreground="")
        bar.grid()
        bar.start(12)
        threading.Thread(target=work, daemon=True).start()
        listen()

    def start_it() -> None:
        try:
            open_app(target / "ProofLens.exe")
        except OSError as e:
            status.config(text=f"ProofLens could not be started: {e}", foreground="#a6262b")
            return
        root.destroy()

    def listen() -> None:
        try:
            while True:
                what, value = said.get_nowait()
                if what == "status":
                    status.config(text=value)
                    cancel.config(state="normal" if value.startswith("Waiting") else "disabled")
                    continue
                state["busy"] = False
                bar.stop()
                bar.grid_remove()
                cancel.config(text="Close", state="normal")
                show.grid(row=0, column=2)
                if what == "installed":
                    if not value[1]:
                        return start_it()
                    status.config(text=f"ProofLens {VERSION} is installed.\n{value[1]}")
                else:
                    status.config(text=value, foreground="#a6262b")
                    again.grid(row=0, column=1, padx=(0, 8))
                return
        except queue.Empty:
            root.after(80, listen)

    def close() -> None:
        if state["busy"]:
            given_up.set()  # heeded while it waits; after that it is a matter of seconds
        else:
            root.destroy()

    root.protocol("WM_DELETE_WINDOW", close)
    cancel = ttk.Button(buttons, text="Cancel", command=close)
    cancel.grid(row=0, column=0, padx=(0, 8))
    again = ttk.Button(buttons, text="Try again", command=begin)
    show = ttk.Button(buttons, text="Open ProofLens", command=start_it)
    begin()
    root.mainloop()
    return 0


def greeting(found: list[Copy], target: Path) -> tuple[str, str]:
    """What the window says about what is installed, and the word on its button."""
    kind = standing(found)
    if kind == "none":
        return (f"It will be installed for you alone, in\n{target}\n"
                "No administrator rights are needed. You can remove it again under Settings, Apps.\n\n"
                "When ProofLens first starts it shows what else it needs (Lean, and Ollama with a model) "
                "and offers to put each in place."), "Install"
    there = _newest(found)
    where = f", in\n{there.folder}"
    others = [c for c in found if c is not there]
    also = "".join(f"\nProofLens {c.version} is also installed, in\n{c.folder}" for c in others)
    all_go = "\nOne copy will be left, in\n" + str(target) if others else ""
    if kind == "older":
        return (f"ProofLens {there.version} is installed{where}{also}\n\n"
                f"{'They' if others else 'It'} will be uninstalled and replaced by {VERSION}.{all_go}\n{KEPT}"), "Update"
    if kind == "same":
        return (f"ProofLens {there.version} is already installed{where}{also}\n\n"
                f"You can reinstall it, if something is wrong with it, or uninstall it.{all_go}\n{KEPT}"), "Reinstall"
    return (f"ProofLens {there.version} is installed{where}{also}\n\n"
            f"That is newer than this setup program, which installs {VERSION}. Do you want to replace the newer version "
            f"with the older one?{all_go}\n{KEPT}"), f"Replace with {VERSION}"


def window(places: Places, chosen: Path | None = None) -> int:
    import queue
    import threading
    import tkinter as tk
    from tkinter import ttk

    root = tk.Tk()
    root.title("ProofLens Setup")
    root.resizable(False, False)
    try:
        root.iconbitmap(default=str(Path(getattr(sys, "_MEIPASS", Path(__file__).parent)) / "ProofLens.ico"))
    except tk.TclError:
        pass
    frame = ttk.Frame(root, padding=22)
    frame.grid()
    ttk.Label(frame, text=f"ProofLens {VERSION}", font=("Segoe UI", 15, "bold")).grid(sticky="w")
    ttk.Label(frame, text="Explains Lean 4 proofs in plain language, on this computer.").grid(sticky="w", pady=(8, 8))
    about = ttk.Label(frame, wraplength=440, justify="left")
    about.grid(sticky="w", pady=(0, 12))
    desktop = tk.BooleanVar(value=True)
    ttk.Checkbutton(frame, text="Put a shortcut on the desktop", variable=desktop).grid(sticky="w")
    status = ttk.Label(frame, text="", wraplength=440, justify="left")
    status.grid(sticky="w", pady=(12, 8))
    buttons = ttk.Frame(frame)
    buttons.grid(sticky="e")
    state: dict = {"exe": None, "kind": "none", "busy": False}

    def look(first: bool = False) -> None:
        """Show what is installed now, and what can be done about it."""
        target = (chosen or choose_target(places)).resolve()
        found = installed(places, target)
        text, word = greeting(found, target)
        state["kind"] = standing(found)
        about.config(text=text)
        if first and found:
            desktop.set(desktop_shortcut_there(places))
        go.config(state="normal", text=word, command=start)
        away.config(state="normal")
        if state["kind"] == "same":
            away.grid(row=0, column=1, padx=(0, 8))
        else:
            away.grid_remove()
        cancel.config(state="normal", text="Close" if found else "Cancel")

    # The work runs on a thread of its own and talks to the window only through this
    # queue: Tk may be touched from the thread that made it and no other.
    said: queue.Queue = queue.Queue()

    def work(what: str, with_desktop: bool, replace_newer: bool) -> None:
        report = lambda line: said.put(("status", line))  # noqa: E731
        try:
            if what == "install":
                said.put(("installed", install(chosen, with_desktop, report=report, places=places,
                                               replace_newer=replace_newer)))
            else:
                uninstall_all(places, chosen, report)
                said.put(("removed", None))
        except Exception as e:  # whatever it is, the window has to say so and go on
            said.put(("failed", str(e) or repr(e)))

    def listen() -> None:
        try:
            while True:
                what, value = said.get_nowait()
                if what == "status":
                    status.config(text=value)
                    continue
                state["busy"] = False
                if what == "installed":
                    state["exe"], note = value
                    about.config(text=f"Installed in\n{state['exe'].parent}")
                    status.config(text=f"ProofLens {VERSION} is installed. You will find it in the Start menu."
                                  + ("\n" + note if note else ""), foreground="#1d7a46")
                    away.grid_remove()
                    go.config(state="normal", text="Open ProofLens", command=start_it)
                    cancel.config(state="normal", text="Close")
                    return
                look()
                if what == "removed":
                    status.config(text="ProofLens was uninstalled. " + KEPT, foreground="#1d7a46")
                    cancel.config(text="Close")
                else:
                    status.config(text=value, foreground="#a6262b")
                    go.config(text="Try again" if state["kind"] in ("none", "older") else go.cget("text"))
                return
        except queue.Empty:
            root.after(80, listen)

    def begin(what: str) -> None:
        state["busy"] = True
        for button in (go, away, cancel):
            button.config(state="disabled")
        status.config(text="Installing…" if what == "install" else "Uninstalling…", foreground="")
        # Agreed to is what the window said: a newer version that came meanwhile was not.
        threading.Thread(target=work, args=(what, desktop.get(), state["kind"] == "newer"), daemon=True).start()
        listen()

    def start() -> None:
        begin("install")

    def start_it() -> None:
        open_app(state["exe"])
        root.destroy()

    def close() -> None:
        if not state["busy"]:  # not halfway: it is a matter of seconds
            root.destroy()

    root.protocol("WM_DELETE_WINDOW", close)
    cancel = ttk.Button(buttons, text="Cancel", command=close)
    cancel.grid(row=0, column=0, padx=(0, 8))
    away = ttk.Button(buttons, text="Uninstall", command=lambda: begin("uninstall"))
    go = ttk.Button(buttons, text="Install", command=start)
    go.grid(row=0, column=2)
    look(first=True)
    root.mainloop()
    return 0


def tell(text: str) -> None:
    """Say something without a window. This program has no console of its own: what it says goes
    where its output was sent, or to the console it was started from."""
    if sys.stderr is not None:
        print(text, file=sys.stderr)
        return
    import ctypes
    from ctypes import wintypes
    kernel = ctypes.WinDLL("kernel32")
    kernel.GetStdHandle.restype = wintypes.HANDLE
    kernel.WriteFile.argtypes = [wintypes.HANDLE, ctypes.c_char_p, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD), ctypes.c_void_p]
    data, done = (text + "\r\n").encode("utf-8"), wintypes.DWORD()
    if kernel.WriteFile(kernel.GetStdHandle(wintypes.DWORD(-12)), data, len(data), ctypes.byref(done), None):
        return
    if kernel.AttachConsole(wintypes.DWORD(-1)):
        try:
            with open("CONOUT$", "w", encoding="utf-8") as console:
                console.write("\n" + text + "\n")
        except OSError:
            pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="ProofLens-Setup")
    parser.add_argument("--quiet", action="store_true", help="install without showing a window")
    parser.add_argument("--update", action="store_true", help="wait until the ProofLens in --dir is closed, replace it and start it again")
    parser.add_argument("--dir", help="where to install (default: where ProofLens is, or your own Programs folder)")
    parser.add_argument("--no-desktop", action="store_true")
    parser.add_argument("--no-shortcuts", action="store_true")
    parser.add_argument("--no-register", action="store_true")
    parser.add_argument("--try-in", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    places = places_in(Path(args.try_in)) if args.try_in else usual_places()
    target = Path(args.dir) if args.dir else None
    if args.update:
        return update_window(places, (target or choose_target(places)).resolve(), registry=not args.no_register)
    if not args.quiet:
        return window(places, target)
    try:
        note = install(target or (places.programs if args.no_register else None), desktop=not args.no_desktop,
                       shortcuts=not args.no_shortcuts, registry=not args.no_register, places=places)[1]
    except (SetupFailed, OSError, subprocess.SubprocessError) as e:
        tell(f"ProofLens was not installed: {e}")
        return 1
    if note:
        tell(note)
    return 0


if __name__ == "__main__":
    sys.exit(main())
