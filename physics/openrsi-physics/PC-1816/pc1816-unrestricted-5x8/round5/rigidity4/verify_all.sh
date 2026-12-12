#!/usr/bin/env bash
set -euo pipefail

unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "=== [1/3] SHA-256 checksum verification ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/3] Exact -O rejection guards ==="
for v in \
  verify_universal_4state.py \
  verify_hesse_povm_local.py \
  verify_real4d_global.py \
  verify_complex4d_global.py; do
  if python3 -O -B "$v" >/dev/null 2>&1; then
    echo "FAIL: $v did not reject -O!"
    exit 1
  fi
  echo "  OK (-O rejected): $v"
done

echo "=== [3/3] Exact standard-library verifiers (stock python3 -B) ==="
python3 -B verify_universal_4state.py
python3 -B verify_hesse_povm_local.py
python3 -B verify_real4d_global.py
python3 -B verify_complex4d_global.py

echo "=== ALL ROUND 5 RIGIDITY4 CHECKS PASSED ==="
