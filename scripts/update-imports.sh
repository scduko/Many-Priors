#!/usr/bin/env bash
# Regenerate the import lists EveryPrior.lean, EveryPriorExamples.lean and EveryPriorTest.lean.
# With --check, fail if a list is out of date. New files must be tracked by git first.
set -euo pipefail
cd "$(dirname "$0")/.."

for lib in EveryPrior EveryPriorExamples EveryPriorTest; do
  # Without --check, mk_all also exits with 1 if it changed a list, so verify afterwards.
  [ "${1:-}" = "--check" ] || lake exe mk_all --lib "$lib" --git || true
  lake exe mk_all --lib "$lib" --git --check
done
