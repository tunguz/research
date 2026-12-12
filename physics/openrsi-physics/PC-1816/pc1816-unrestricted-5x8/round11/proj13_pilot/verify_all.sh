#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

echo "=== 1. Verifying SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

echo "=== 2. Checking tree hygiene (0 caches / tmp / Mach-O / ELF) ==="
BAD_CACHE=$(find . -name '__pycache__' -o -name '*.pyc' -o -name '*.tmp' | wc -l | tr -d ' ')
test "$BAD_CACHE" -eq 0
BAD_BIN=$(find . -type f -exec file {} + | grep -E "Mach-O|ELF" | wc -l | tr -d ' ' || true)
test "$BAD_BIN" -eq 0
echo "Tree hygiene OK (0 caches/tmp/binaries)."

echo "=== 3. Checking direct CLI refusal (-O, PYTHONOPTIMIZE=1, --bogus) ==="
if /usr/bin/python3 -O -B verify_proj13_pilot_r11.py >/dev/null 2>&1; then
  echo "FAIL: -O was accepted!"; exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_proj13_pilot_r11.py >/dev/null 2>&1; then
  echo "FAIL: PYTHONOPTIMIZE=1 was accepted!"; exit 1
fi
if /usr/bin/python3 -B verify_proj13_pilot_r11.py --bogus >/dev/null 2>&1; then
  echo "FAIL: --bogus was accepted!"; exit 1
fi
echo "CLI refusal guards OK (3/3)."

echo "=== 4. Running stock Python 3.9+ stdlib verifier with --selftest ==="
/usr/bin/python3 -B verify_proj13_pilot_r11.py --selftest
