#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

T0="$(python3 -B -c 'import time; print(f"{time.time():.6f}")')"

echo "=== Round 9 nonmax_lattice: standalone stdlib verification ==="
echo "Python: $(python3 -B --version)"

echo "--- [1/3] SHA256SUMS integrity check ---"
shasum -a 256 -c SHA256SUMS

echo "--- [2/3] Verify -O, PYTHONOPTIMIZE=1, and --bogus rejection ---"
if python3 -O -B verify_nonmax_lattice_r9.py >/dev/null 2>&1; then
  echo "FAIL: verify_nonmax_lattice_r9.py accepted -O" >&2
  exit 1
fi
if PYTHONOPTIMIZE=1 python3 -B verify_nonmax_lattice_r9.py >/dev/null 2>&1; then
  echo "FAIL: verify_nonmax_lattice_r9.py accepted PYTHONOPTIMIZE=1" >&2
  exit 1
fi
if python3 -B verify_nonmax_lattice_r9.py --bogus >/dev/null 2>&1; then
  echo "FAIL: verify_nonmax_lattice_r9.py accepted --bogus" >&2
  exit 1
fi
echo "OK: 3/3 -O / PYTHONOPTIMIZE=1 / --bogus CLI checks rejected."

echo "--- [3/3] Exact verifier (Z/Q twisted + Z[i]/Q(i) gauss2 certs + receipts + 36 neg ctrls) ---"
python3 -B verify_nonmax_lattice_r9.py --selftest

T1="$(python3 -B -c 'import sys, time; print(f"{time.time() - float(sys.argv[1]):.2f}")' "$T0")"
echo "=== ALL ROUND 9 nonmax_lattice CHECKS PASSED in ${T1}s ==="
