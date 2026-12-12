#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"

echo "=== [1/5] Checking SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS >/dev/null
echo "[PASS] SHA256SUMS ($(wc -l < SHA256SUMS | tr -d ' ') files OK)."

echo "=== [2/5] Checking -O and PYTHONOPTIMIZE=1 rejection ==="
for scr in verify_real2_z_r7.py independent_verify_real2_bareiss_r7.py reconcile_real2_r7.py; do
  if python3 -O -B "$scr" >/dev/null 2>&1; then
    echo "[FAIL] $scr accepted -O!" >&2
    exit 1
  fi
  if PYTHONOPTIMIZE=1 python3 -B "$scr" >/dev/null 2>&1; then
    echo "[FAIL] $scr accepted PYTHONOPTIMIZE=1!" >&2
    exit 1
  fi
done
echo "[PASS] All 3 standalone scripts reject -O and PYTHONOPTIMIZE=1."

echo "=== [3/5] Primary exact pure-Z verifier (Sylvester + Fraction LDL^T + selftest) ==="
python3 -B verify_real2_z_r7.py --selftest certs/real2_r7_s*.json.gz

echo "=== [4/5] Independent zero-shared-import verifier (3x3 integer Bareiss + selftest) ==="
python3 -B independent_verify_real2_bareiss_r7.py --selftest certs/real2_r7_s*.json.gz

echo "=== [5/5] Standalone 80-orbit O(3, Z) reconciliation (R4 + R6 + R7 = 80/80) ==="
python3 -B reconcile_real2_r7.py

echo "=== ALL ROUND 7 real2 EXACT CHECKS PASSED ==="
