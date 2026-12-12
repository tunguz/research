#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "=== 1. Check for forbidden cache/binary artifacts ==="
bad=$(find . -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.tmp' -o -name '*.so' -o -name '*.dylib')
if [ -n "$bad" ]; then
  echo "FATAL: forbidden artifacts found: $bad" >&2
  exit 1
fi
echo "Clean tree OK (0 cache/binary artifacts)."

echo "=== 2. Verify SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

echo "=== 3. Verify -O / PYTHONOPTIMIZE=1 / --bogus rejections on both verifiers ==="
for v in verify_exceptional_r9.py independent_verify_exceptional_r9.py; do
  if /usr/bin/python3 -B -O "$v" >/dev/null 2>&1; then
    echo "FATAL: $v accepted -O!" >&2; exit 1
  fi
  if PYTHONOPTIMIZE=1 /usr/bin/python3 -B "$v" >/dev/null 2>&1; then
    echo "FATAL: $v accepted PYTHONOPTIMIZE=1!" >&2; exit 1
  fi
  if /usr/bin/python3 -B "$v" --bogus >/dev/null 2>&1; then
    echo "FATAL: $v accepted --bogus!" >&2; exit 1
  fi
done
echo "All 6/6 CLI & optimize guards rejected cleanly."

echo "=== 4. Primary zero-float stdlib verifier (with 32/32 hostile negative controls) ==="
/usr/bin/python3 -B verify_exceptional_r9.py

echo "=== 5. Zero-shared-import independent reverse-LDL verifier ==="
/usr/bin/python3 -B independent_verify_exceptional_r9.py

echo "=== ALL ROUND 9 EXCEPTIONAL CHECKS PASSED ==="
