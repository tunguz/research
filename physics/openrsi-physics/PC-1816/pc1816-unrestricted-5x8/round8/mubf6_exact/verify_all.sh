#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

T0="$(python3 -B -c 'import time; print(f"{time.time():.6f}")')"

echo "=== Round 8 Wave 2 mubf6_exact: standalone stdlib verification ==="
echo "Python: $(python3 -B --version)"

echo "--- [1/4] SHA256SUMS integrity check ---"
shasum -a 256 -c SHA256SUMS

echo "--- [2/4] Verify -O and PYTHONOPTIMIZE=1 rejection on both stdlib verifiers ---"
for sc in verify_mubf6_allstate_r8w2.py independent_verify_mubf6_r8w2.py; do
  if python3 -O -B "$sc" >/dev/null 2>&1; then
    echo "FAIL: $sc accepted -O" >&2
    exit 1
  fi
  if PYTHONOPTIMIZE=1 python3 -B "$sc" >/dev/null 2>&1; then
    echo "FAIL: $sc accepted PYTHONOPTIMIZE=1" >&2
    exit 1
  fi
done
echo "OK: 4/4 -O / PYTHONOPTIMIZE=1 CLI checks rejected."

echo "--- [3/4] Primary exact verifier (Z[sqrt(-3)] & Z[sqrt(2)] Sylvester + 44 neg ctrls) ---"
python3 -B verify_mubf6_allstate_r8w2.py --selftest

echo "--- [4/4] Independent zero-shared-import verifier (Z[omega] rev-LDL^dag + Bareiss/rev-LDL^T + Gauss + 18 neg ctrls) ---"
python3 -B independent_verify_mubf6_r8w2.py --selftest

T1="$(python3 -B -c 'import sys, time; print(f"{time.time() - float(sys.argv[1]):.2f}")' "$T0")"
echo "=== ALL ROUND 8 WAVE 2 mubf6_exact CHECKS PASSED in ${T1}s ==="
