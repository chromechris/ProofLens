"""ProofLens-Setup.exe: installs the desktop app for the person running it.

It copies the app into the user's own Programs folder, adds a Start-menu shortcut (and one on
the desktop, if wanted) and an entry under "Installed apps" for removing it again. Nothing
needs administrator rights, and nothing outside the user's profile is touched.

    ProofLens-Setup.exe                      the window
    ProofLens-Setup.exe --quiet              install without a window
    ProofLens-Setup.exe --quiet --dir D:\\x   ... into another folder
    ProofLens-Setup.exe --quiet --no-shortcuts --no-register   copy the files only (used by the tests)
"""
from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

APP = "ProofLens"
VERSION = "1.0.0"
PUBLISHER = "ProofLens"
UNINSTALL_KEY = r"Software\Microsoft\Windows\CurrentVersion\Uninstall\ProofLens"
_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

UNINSTALL_SCRIPT = r"""# Removes ProofLens. Saved readings and settings in %LOCALAPPDATA%\ProofLens are kept.
param([string]$Target, [switch]$Quiet)
function Say([string]$text) { if (-not $Quiet) { [System.Windows.Forms.MessageBox]::Show($text, 'ProofLens') | Out-Null } }
Add-Type -AssemblyName System.Windows.Forms
if (-not $Target) {
    # A script cannot delete the folder it is running from: go on from a copy elsewhere.
    $mine = $MyInvocation.MyCommand.Path
    $here = Split-Path -Parent $mine
    $copy = Join-Path $env:TEMP 'prooflens-uninstall.ps1'
    Copy-Item $mine $copy -Force
    $more = if ($Quiet) { ' -Quiet' } else { '' }
    Start-Process powershell -WindowStyle Hidden -ArgumentList "-NoProfile -ExecutionPolicy Bypass -File `"$copy`" -Target `"$here`"$more"
    exit
}
if (Get-Process -Name ProofLens -ErrorAction SilentlyContinue | Where-Object { $_.Path -and $_.Path.StartsWith($Target, 'OrdinalIgnoreCase') }) {
    Say 'ProofLens is open. Close it, then remove it again.'
    exit 1
}
# Shortcuts and the entry under Installed apps go only if they are this copy's: another
# copy of ProofLens may be installed elsewhere.
$shell = New-Object -ComObject WScript.Shell
foreach ($folder in @([Environment]::GetFolderPath('Programs'), [Environment]::GetFolderPath('Desktop'))) {
    $link = Join-Path $folder 'ProofLens.lnk'
    if ((Test-Path $link) -and ($shell.CreateShortcut($link).TargetPath -eq (Join-Path $Target 'ProofLens.exe'))) { Remove-Item $link }
}
$key = 'HKCU:\Software\Microsoft\Windows\CurrentVersion\Uninstall\ProofLens'
if ((Test-Path $key) -and ((Get-ItemProperty $key).InstallLocation -eq $Target)) { Remove-Item $key -Recurse }
# Only a folder that holds the program is removed, whatever this script was told.
if (Test-Path (Join-Path $Target 'ProofLens.exe')) { Remove-Item $Target -Recurse -Force -ErrorAction SilentlyContinue }
Say "ProofLens was removed.`n`nThe readings it saved and its settings were kept, in:`n$env:LOCALAPPDATA\ProofLens"
"""


class SetupFailed(Exception):
    pass


def payload() -> Path:
    """The app, zipped: inside the setup program, or beside this script when run from source."""
    base = Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent.parent / "dist"))
    return base / "ProofLens-win64.zip"


def default_target() -> Path:
    local = os.environ.get("LOCALAPPDATA") or str(Path.home() / "AppData" / "Local")
    return Path(local) / "Programs" / APP


def _powershell(script: str) -> str:
    done = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", script],
                          capture_output=True, text=True, timeout=120, creationflags=_NO_WINDOW)
    if done.returncode != 0:
        raise SetupFailed((done.stderr or done.stdout).strip()[-400:])
    return done.stdout.strip()


def _quote(text: str) -> str:
    return "'" + text.replace("'", "''") + "'"


def make_shortcuts(target: Path, desktop: bool, folders: list[Path] | None = None) -> None:
    """A shortcut to the program in the Start menu and, if wanted, on the desktop (or in
    `folders`, for the tests). Windows is asked where those are: they can be moved."""
    exe = target / "ProofLens.exe"
    places = ([_quote(str(f)) for f in folders] if folders is not None else
              ["[Environment]::GetFolderPath('Programs')"] + (["[Environment]::GetFolderPath('Desktop')"] if desktop else []))
    lines = ["$shell = New-Object -ComObject WScript.Shell"]
    for place in places:
        lines += [f"$link = $shell.CreateShortcut((Join-Path ({place}) 'ProofLens.lnk'))",
                  f"$link.TargetPath = {_quote(str(exe))}", f"$link.WorkingDirectory = {_quote(str(target))}",
                  f"$link.IconLocation = {_quote(str(exe))}",
                  "$link.Description = 'Explain Lean 4 proofs'", "$link.Save()"]
    _powershell("; ".join(lines))


def register(target: Path) -> None:
    """The entry under Settings > Apps > Installed apps, with its way of removing the app."""
    import winreg

    size_kb = sum(f.stat().st_size for f in target.rglob("*") if f.is_file()) // 1024
    remove = (f'powershell.exe -NoProfile -ExecutionPolicy Bypass -WindowStyle Hidden -File "{target / "uninstall.ps1"}"')
    with winreg.CreateKey(winreg.HKEY_CURRENT_USER, UNINSTALL_KEY) as key:
        for name, value in (("DisplayName", APP), ("DisplayVersion", VERSION), ("Publisher", PUBLISHER),
                            ("InstallLocation", str(target)), ("DisplayIcon", str(target / "ProofLens.exe")),
                            ("UninstallString", remove)):
            winreg.SetValueEx(key, name, 0, winreg.REG_SZ, value)
        for name, value in (("EstimatedSize", size_kb), ("NoModify", 1), ("NoRepair", 1)):
            winreg.SetValueEx(key, name, 0, winreg.REG_DWORD, value)


def install(target: Path, desktop: bool = True, shortcuts: bool = True, registry: bool = True,
            report=lambda line: None) -> Path:
    """Put the app in `target` and return the program to start."""
    source = payload()
    if not source.is_file():
        raise SetupFailed(f"The setup program is incomplete: {source.name} is missing.")
    target = target.resolve()
    exe = target / "ProofLens.exe"
    if target.exists() and any(target.iterdir()) and not exe.exists():
        raise SetupFailed(f"{target} holds something other than ProofLens. Choose an empty folder.")
    if exe.exists():
        report("Removing the version installed before…")
        try:
            exe.rename(exe)  # refused while the program is running
            shutil.rmtree(target)
        except OSError as e:
            raise SetupFailed("ProofLens is open, or its folder is in use. Close it and try again.") from e
    report("Copying the program…")
    target.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(source) as archive:
        archive.extractall(target)
    if not exe.is_file():
        raise SetupFailed("The program was not copied completely.")
    (target / "uninstall.ps1").write_text(UNINSTALL_SCRIPT, encoding="utf-8-sig")
    if shortcuts:
        report("Adding ProofLens to the Start menu…")
        make_shortcuts(target, desktop)
    if registry:
        register(target)
    report("Done.")
    return exe


def window() -> int:
    import queue
    import threading
    import tkinter as tk
    from tkinter import ttk

    root = tk.Tk()
    root.title("Install ProofLens")
    root.resizable(False, False)
    try:
        root.iconbitmap(default=str(Path(getattr(sys, "_MEIPASS", Path(__file__).parent)) / "ProofLens.ico"))
    except tk.TclError:
        pass
    frame = ttk.Frame(root, padding=22)
    frame.grid()
    ttk.Label(frame, text=f"ProofLens {VERSION}", font=("Segoe UI", 15, "bold")).grid(sticky="w")
    ttk.Label(frame, wraplength=440, justify="left", text=(
        "Explains Lean 4 proofs in plain language, on this computer.\n\n"
        f"It will be installed for you alone, in\n{default_target()}\n"
        "No administrator rights are needed. You can remove it again under Settings, Apps.\n\n"
        "When ProofLens first starts it shows what else it needs (Lean, and Ollama with a model) "
        "and offers to put each in place.")).grid(sticky="w", pady=(8, 12))
    desktop = tk.BooleanVar(value=True)
    ttk.Checkbutton(frame, text="Put a shortcut on the desktop", variable=desktop).grid(sticky="w")
    status = ttk.Label(frame, text="", wraplength=440, justify="left")
    status.grid(sticky="w", pady=(12, 8))
    buttons = ttk.Frame(frame)
    buttons.grid(sticky="e")
    state: dict = {"exe": None}

    def finished(exe: Path | None, problem: str) -> None:
        if problem:
            status.config(text=problem, foreground="#a6262b")
            go.config(state="normal", text="Try again")
            return
        state["exe"] = exe
        status.config(text="ProofLens is installed. You will find it in the Start menu.", foreground="#1d7a46")
        go.config(state="normal", text="Open ProofLens", command=open_app)
        cancel.config(text="Close")

    # The copying runs on a thread of its own and talks to the window only through this
    # queue: Tk may be touched from the thread that made it and no other.
    said: queue.Queue = queue.Queue()

    def work(with_desktop: bool) -> None:
        try:
            exe = install(default_target(), with_desktop, report=lambda line: said.put(("status", line)))
            said.put(("done", exe))
        except (SetupFailed, OSError, subprocess.SubprocessError) as e:
            said.put(("failed", str(e)))

    def listen() -> None:
        try:
            while True:
                what, value = said.get_nowait()
                if what == "status":
                    status.config(text=value)
                else:
                    return finished(value if what == "done" else None, value if what == "failed" else "")
        except queue.Empty:
            root.after(80, listen)

    def start() -> None:
        go.config(state="disabled")
        status.config(text="Installing…", foreground="")
        threading.Thread(target=work, args=(desktop.get(),), daemon=True).start()
        listen()

    def open_app() -> None:
        subprocess.Popen([str(state["exe"])], cwd=str(state["exe"].parent))
        root.destroy()

    cancel = ttk.Button(buttons, text="Cancel", command=root.destroy)
    cancel.grid(row=0, column=0, padx=(0, 8))
    go = ttk.Button(buttons, text="Install", command=start)
    go.grid(row=0, column=1)
    root.mainloop()
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="ProofLens-Setup")
    parser.add_argument("--quiet", action="store_true", help="install without showing a window")
    parser.add_argument("--dir", help="where to install (default: your own Programs folder)")
    parser.add_argument("--no-desktop", action="store_true")
    parser.add_argument("--no-shortcuts", action="store_true")
    parser.add_argument("--no-register", action="store_true")
    args = parser.parse_args(argv)
    if not args.quiet:
        return window()
    try:
        install(Path(args.dir) if args.dir else default_target(), desktop=not args.no_desktop,
                shortcuts=not args.no_shortcuts, registry=not args.no_register)
    except (SetupFailed, OSError) as e:
        print(f"ProofLens was not installed: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
