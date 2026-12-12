#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

cd "$(dirname "$0")"
T0=$(python3 -B -c "import time; print(time.time())")

echo "=== [1/6] Verify SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS >/dev/null
echo "SHA256SUMS OK ($(wc -l < SHA256SUMS | tr -d ' ') files)"

echo "=== [2/6] Confirm -O / PYTHONOPTIMIZE=1 rejection on all stdlib verifiers ==="
for s in verify_zsqrt3_r6.py independent_verify_zw_r6.py verify_real2_z_r6.py reconcile_results_r6.py; do
    if python3 -O -B "$s" >/dev/null 2>&1; then
        echo "FAIL: $s accepted -O!" >&2
        exit 1
    fi
    if PYTHONOPTIMIZE=1 python3 -B "$s" >/dev/null 2>&1; then
        echo "FAIL: $s accepted PYTHONOPTIMIZE=1!" >&2
        exit 1
    fi
done
echo "4/4 stdlib scripts rejected -O and PYTHONOPTIMIZE=1"

echo "=== [3/6] Primary Z[sqrt(-3)] verifier + hostile negative controls ==="
python3 -B verify_zsqrt3_r6.py --selftest certs/e57_m*_r6_s*.json.gz certs/hybrid_e57_titov_r6_s*.json.gz

echo "=== [4/6] Independent ZERO-SHARED-IMPORT Z[omega]/Q(omega) LDL^T verifier ==="
python3 -B independent_verify_zw_r6.py certs/e57_m*_r6_s*.json.gz certs/hybrid_e57_titov_r6_s*.json.gz

echo "=== [5/6] Standalone pure-Z real2 verifier (Sylvester + Fraction LDL^T) + neg ctrls ==="
python3 -B verify_real2_z_r6.py --selftest certs/real2_r6_s*.json.gz

echo "=== [6/6] Standalone reconciler (K == 44//m, disjoint R3/R5/R6, shard caps, receipts) ==="
python3 -B reconcile_results_r6.py

python3 -B -c "import time; print(f'ALL ROUND 6 lib8to11 CHECKS PASSED in {time.time() - float(${T0}):.2f}s')"
