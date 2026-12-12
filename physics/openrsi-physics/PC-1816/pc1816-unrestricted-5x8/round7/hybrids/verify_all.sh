#!/usr/bin/env bash
# End-to-end exact stdlib verification for round7/hybrids (stock python3 3.9+).
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"
T0="$(python3 -c 'import time; print(time.time())')"

echo "[1/5] Checking SHA-256 manifest..."
shasum -a 256 -c SHA256SUMS >/dev/null
echo "  OK: $(wc -l < SHA256SUMS | tr -d ' ') files verified."

echo "[2/5] Checking -O and PYTHONOPTIMIZE=1 rejection on all 3 stdlib scripts..."
for sc in verify_hybrids_zsqrt3_r7.py independent_verify_hybrids_zw_r7.py reconcile_hybrids_r7.py; do
  if python3 -O -B "$sc" >/dev/null 2>&1; then
    echo "FAIL: $sc accepted -O" >&2
    exit 1
  fi
  if PYTHONOPTIMIZE=1 python3 -B "$sc" >/dev/null 2>&1; then
    echo "FAIL: $sc accepted PYTHONOPTIMIZE=1" >&2
    exit 1
  fi
done
echo "  OK: 3/3 stdlib scripts reject both -O and PYTHONOPTIMIZE=1."

shopt -s nullglob
SHARDS=(certs/hybrid_e57_titov_r7_s*.json.gz)
if [[ ${#SHARDS[@]} -eq 0 ]]; then
  echo "FAIL: no certificate shards found under certs/" >&2
  exit 1
fi

echo "[3/5] Primary Z[sqrt(-3)] Sylvester verifier + --selftest..."
python3 -B verify_hybrids_zsqrt3_r7.py --selftest "${SHARDS[@]}"

echo "[4/5] Independent zero-shared-import Z[omega]/Q(omega) LDL^dag verifier..."
python3 -B independent_verify_hybrids_zw_r7.py "${SHARDS[@]}"

echo "[5/5] Standalone cumulative R5+R6+R7 reconciliation..."
python3 -B reconcile_hybrids_r7.py

python3 -c "import time; print(f'ALL ROUND 7 HYBRIDS CHECKS PASSED in {time.time() - float($T0):.2f}s.')"
