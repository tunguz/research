#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "=== [1/4] Checking SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/4] Verifying -O and PYTHONOPTIMIZE=1 rejection guards ==="
if /usr/bin/python3 -B -O verify_universal_section1.py >/dev/null 2>&1; then
    echo "ERROR: verify_universal_section1.py failed to reject -O!" >&2
    exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_universal_section1.py >/dev/null 2>&1; then
    echo "ERROR: verify_universal_section1.py failed to reject PYTHONOPTIMIZE=1!" >&2
    exit 1
fi
echo "  [PASS] -O and PYTHONOPTIMIZE=1 rejected with nonzero exit."

echo "=== [3/4] Running standalone exact verifier (stock Python 3.9 stdlib only) ==="
/usr/bin/python3 -B verify_universal_section1.py

echo "=== [4/4] Checking hygiene (no __pycache__, .pyc, .pyo, .so, .tmp) ==="
BAD_FILES="$(find "$DIR" \( -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.so' -o -name '*.dylib' -o -name '*.tmp' \) -print)"
if [ -n "$BAD_FILES" ]; then
    echo "ERROR: Forbidden cache/binary artifacts found:" >&2
    echo "$BAD_FILES" >&2
    exit 1
fi
echo "  [PASS] Hygiene OK."
echo "=== ALL ROUND 7 T5_STEP6 CHECKS PASSED ==="
