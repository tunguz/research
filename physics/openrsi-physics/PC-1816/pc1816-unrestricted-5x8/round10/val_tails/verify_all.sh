#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "=== Round 10 Line 5 (val_tails) Verification Suite ==="
echo "[1/5] Checking SHA256SUMS..."
shasum -a 256 -c SHA256SUMS

echo "[2/5] Checking tree hygiene (0 __pycache__/.pyc/.tmp/Mach-O/ELF)..."
if find "$DIR" \( -name "__pycache__" -o -name "*.pyc" -o -name "*.tmp" \) | grep -q .; then
  echo "ERROR: Forbidden cache/temp artifact found!" >&2
  exit 1
fi
if file "$DIR"/* "$DIR"/certs/* "$DIR"/results/* | grep -qiE "Mach-O|ELF"; then
  echo "ERROR: Compiled binary found!" >&2
  exit 1
fi
echo "  Tree hygiene PASSED (0 __pycache__/.pyc/.tmp/Mach-O/ELF)."

echo "[3/5] Checking hostile CLI/optimize guards (6/6)..."
for s in verify_val_tails_r10.py independent_verify_val_tails_r10.py; do
  if /usr/bin/python3 -O -B "$s" >/dev/null 2>&1; then
    echo "ERROR: $s accepted -O!" >&2; exit 1
  fi
  if PYTHONOPTIMIZE=1 /usr/bin/python3 -B "$s" >/dev/null 2>&1; then
    echo "ERROR: $s accepted PYTHONOPTIMIZE=1!" >&2; exit 1
  fi
  if /usr/bin/python3 -B "$s" --bogus >/dev/null 2>&1; then
    echo "ERROR: $s accepted --bogus!" >&2; exit 1
  fi
done
echo "  Hostile CLI/optimize guards PASSED (6/6 refused)."

echo "[4/5] Running primary zero-float exact verifier (verify_val_tails_r10.py)..."
/usr/bin/python3 -B verify_val_tails_r10.py

echo "[5/5] Running independent zero-float reverse-LDL verifier (independent_verify_val_tails_r10.py)..."
/usr/bin/python3 -B independent_verify_val_tails_r10.py

echo "=== ALL round10/val_tails CHECKS PASSED ==="
