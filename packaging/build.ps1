# Builds the app (dist\ProofLens\ProofLens.exe), the same as one zip (dist\ProofLens-win64.zip)
# and its installer (dist\ProofLens-Setup.exe). Run from anywhere:  .\packaging\build.ps1
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
Set-Location $root

if (-not (Test-Path .venv\Scripts\python.exe)) {
    python -m venv .venv
}
.\.venv\Scripts\python.exe -m pip install --quiet --disable-pip-version-check pywebview pyinstaller

# The Lean reader, compiled here so that it need not be on every computer the app goes to.
.\.venv\Scripts\python.exe packaging\reader.py
if ($LASTEXITCODE -ne 0) { throw "Could not compile the Lean reader" }

# PyInstaller's working files go to build-app\ so they stay clear of build\,
# where the command-line tool writes its pages.
.\.venv\Scripts\python.exe -m PyInstaller --noconfirm --clean `
    --distpath dist --workpath build-app packaging\ProofLens.spec
if ($LASTEXITCODE -ne 0) { throw "PyInstaller failed" }

Write-Host "Built $root\dist\ProofLens\ProofLens.exe"

# The same folder as one file to pass on, and the installer that carries it.
if (Test-Path dist\ProofLens-win64.zip) { Remove-Item dist\ProofLens-win64.zip }
.\.venv\Scripts\python.exe -c "import shutil; shutil.make_archive('dist/ProofLens-win64', 'zip', 'dist/ProofLens')"
if ($LASTEXITCODE -ne 0) { throw "Could not zip the app" }
.\.venv\Scripts\python.exe -m PyInstaller --noconfirm --clean `
    --distpath dist --workpath build-app packaging\ProofLensSetup.spec
if ($LASTEXITCODE -ne 0) { throw "PyInstaller failed on the installer" }
Write-Host "Built $root\dist\ProofLens-Setup.exe"
