#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "=== [1/5] SHA-256 integrity check ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/5] Fail-closed -O assertion guard checks ==="
for scr in verify_e57_allstate_zsqrt3.py independent_verify_zw.py reconcile_results.py; do
    if python3 -B -O "$scr" >/dev/null 2>&1; then
        echo "FAIL: $scr accepted -O!" >&2
        exit 1
    fi
    echo "  OK: $scr rejected python3 -O"
done

echo "=== [3/5] Primary Z[sqrt(-3)] exact all-state verifier + 34 negative controls ==="
python3 -B verify_e57_allstate_zsqrt3.py --selftest certs/*.json.gz

echo "=== [4/5] Zero-shared-import Z[omega]/Q(omega) LDL^T independent verifier ==="
python3 -B independent_verify_zw.py certs/*.json.gz

echo "=== [5/5] Exact orbit-sum, monotonicity, and numerical-receipt reconciliation ==="
python3 -B reconcile_results.py

echo "=== ALL ROUND 5 LIB8TO11 CHECKS PASSED ==="
