#!/usr/bin/env bash
# Run the case study and the randomized verification (requires SWI-Prolog >= 9).
# Usage (from the repository root): bash scripts/run_all.sh
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$ROOT/results"
swipl -q -g main -t halt "$ROOT/src/case_study.pl" | tee "$ROOT/results/case_study.log"
swipl -q -g main -t halt "$ROOT/src/evaluation.pl" | tee "$ROOT/results/evaluation.log"
