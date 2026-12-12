#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

cd "$(dirname "$0")"

echo "=== [1/4] Verifying SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/4] Confirming -O rejection ==="
if python3 -O -B verify_peres_deform_r8.py >/dev/null 2>&1; then
    echo "FAIL: verify_peres_deform_r8.py accepted -O!" >&2
    exit 1
fi
echo "PASS: python3 -O -B rejected (nonzero exit)."

echo "=== [3/4] Confirming PYTHONOPTIMIZE=1 rejection ==="
if PYTHONOPTIMIZE=1 python3 -B verify_peres_deform_r8.py >/dev/null 2>&1; then
    echo "FAIL: verify_peres_deform_r8.py accepted PYTHONOPTIMIZE=1!" >&2
    exit 1
fi
echo "PASS: PYTHONOPTIMIZE=1 rejected (nonzero exit)."

echo "=== [4/4] Running standalone stdlib exact verifier + 32 hostile negative controls ==="
python3 -B verify_peres_deform_r8.py --selftest
echo "=== verify_all.sh COMPLETE (PASS) ==="
