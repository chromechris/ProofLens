# Builds dist\ProofLens\ProofLens.exe. Run from anywhere:  .\packaging\build.ps1
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
Set-Location $root

if (-not (Test-Path .venv\Scripts\python.exe)) {
    python -m venv .venv
}
.\.venv\Scripts\python.exe -m pip install --quiet --disable-pip-version-check pywebview pyinstaller

# PyInstaller's working files go to build-app\ so they stay clear of build\,
# where the command-line tool writes its pages.
.\.venv\Scripts\python.exe -m PyInstaller --noconfirm --clean `
    --distpath dist --workpath build-app packaging\ProofLens.spec
if ($LASTEXITCODE -ne 0) { throw "PyInstaller failed" }

Write-Host "Built $root\dist\ProofLens\ProofLens.exe"
