#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "=== [1/4] Checking SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/4] Verifying -O rejection guard ==="
if /usr/bin/python3 -B -O verify_c2_4outcome.py >/dev/null 2>&1; then
    echo "ERROR: verify_c2_4outcome.py failed to reject -O!" >&2
    exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_c2_4outcome.py >/dev/null 2>&1; then
    echo "ERROR: verify_c2_4outcome.py failed to reject PYTHONOPTIMIZE=1!" >&2
    exit 1
fi
echo "  [PASS] -O and PYTHONOPTIMIZE=1 rejected with nonzero exit."

echo "=== [3/4] Running standalone exact verifier (stock Python 3.9 stdlib only) ==="
/usr/bin/python3 -B verify_c2_4outcome.py

echo "=== [4/4] Checking hygiene (no __pycache__, .pyc, .so; cert size <= 150 MiB) ==="
BAD_FILES="$(find "$DIR" \( -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.so' \) -print)"
if [ -n "$BAD_FILES" ]; then
    echo "ERROR: Forbidden cache/binary artifacts found:" >&2
    echo "$BAD_FILES" >&2
    exit 1
fi
CERT_BYTES="$(wc -c < "$DIR/certs/cert_c2_exact_t1.json.gz" | tr -d ' ')"
if [ "$CERT_BYTES" -gt 157286400 ]; then
    echo "ERROR: cert_c2_exact_t1.json.gz exceeds 150 MiB ($CERT_BYTES B)!" >&2
    exit 1
fi
echo "  [PASS] Hygiene OK (cert_c2_exact_t1.json.gz = ${CERT_BYTES} B)."
echo "=== ALL ROUND 6 RIGIDITY_C2 CHECKS PASSED ==="
