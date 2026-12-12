#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

T0="$(python3 -B -c 'import time; print(f"{time.time():.6f}")')"

echo "=== Round 8 hunt_alg_povm: standalone stdlib verification ==="
echo "Python: $(python3 -B --version)"

echo "--- [1/5] SHA256SUMS integrity check ---"
shasum -a 256 -c SHA256SUMS

echo "--- [2/5] Verify -O and PYTHONOPTIMIZE=1 rejection on all 5 stdlib scripts ---"
SCRIPTS=(
  verify_zsqrt3_r8.py
  independent_verify_zsqrt3_zw_r8.py
  verify_zsqrt2_r8.py
  independent_verify_zsqrt2_r8.py
  verify_receipts_r8.py
)
for sc in "${SCRIPTS[@]}"; do
  if python3 -O -B "$sc" >/dev/null 2>&1; then
    echo "FAIL: $sc accepted -O" >&2
    exit 1
  fi
  if PYTHONOPTIMIZE=1 python3 -B "$sc" >/dev/null 2>&1; then
    echo "FAIL: $sc accepted PYTHONOPTIMIZE=1" >&2
    exit 1
  fi
done
echo "OK: all ${#SCRIPTS[@]}/${#SCRIPTS[@]} stdlib scripts reject -O and PYTHONOPTIMIZE=1."

echo "--- [3/5] Dual exact verification: Z[sqrt(-3)] & independent Z[omega] LDL^dag ---"
python3 -B verify_zsqrt3_r8.py --selftest certs/flagships_zsqrt3_r8.json.gz
python3 -B independent_verify_zsqrt3_zw_r8.py certs/flagships_zsqrt3_r8.json.gz

echo "--- [4/5] Dual exact verification: Z[sqrt(2)] Sylvester & independent Bareiss + LDL^T ---"
Z2_SHARDS=(certs/flagships_zsqrt2_r8.json.gz)
if [[ -f certs/peres33_emptyw_zsqrt2_r8.json.gz ]]; then
  Z2_SHARDS+=(certs/peres33_emptyw_zsqrt2_r8.json.gz)
fi
python3 -B verify_zsqrt2_r8.py --selftest "${Z2_SHARDS[@]}"
python3 -B independent_verify_zsqrt2_r8.py "${Z2_SHARDS[@]}"

echo "--- [5/5] Exact Peres-33 7x7=49 witness (+14 neg ctrls) & full receipt audit ---"
python3 -B verify_receipts_r8.py

T1="$(python3 -B -c 'import sys, time; print(f"{time.time() - float(sys.argv[1]):.2f}")' "$T0")"
echo "=== ALL ROUND 8 hunt_alg_povm CHECKS PASSED in ${T1}s ==="
