# Run the case study and the randomized verification (requires SWI-Prolog >= 9).
# Usage (from the repository root): powershell -ExecutionPolicy Bypass -File scripts\run_all.ps1
$ErrorActionPreference = "Stop"
$root = Split-Path -Parent $PSScriptRoot
New-Item -ItemType Directory -Force "$root\results" | Out-Null
swipl -q -g main -t halt "$root\src\case_study.pl" | Tee-Object "$root\results\case_study.log"
swipl -q -g main -t halt "$root\src\evaluation.pl" | Tee-Object "$root\results\evaluation.log"
