#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "=== [1/3] Checking SHA256SUMS integrity ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/3] Confirming -O and PYTHONOPTIMIZE=1 are refused ==="
if /usr/bin/python3 -O -B verify_proj13_skel_r9.py >/dev/null 2>&1; then
  echo "ERROR: verify_proj13_skel_r9.py did not refuse -O!" >&2
  exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_proj13_skel_r9.py >/dev/null 2>&1; then
  echo "ERROR: verify_proj13_skel_r9.py did not refuse PYTHONOPTIMIZE=1!" >&2
  exit 1
fi
echo "Refusal of -O and PYTHONOPTIMIZE=1: PASS"

echo "=== [3/3] Running standalone Python 3.9 stdlib verifier + hostile selftest ==="
/usr/bin/python3 -B verify_proj13_skel_r9.py --selftest
