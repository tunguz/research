#!/usr/bin/env bash
set -euo pipefail

# Standalone sandboxed replay script for PC-1816 Round 7 — Seven-Basis Fourier
# Configuration (round7/fourier7/).
# Requires ONLY stock macOS Python 3.9+ (stdlib only), zero network, zero binaries.
# Rejects both `-O` and `PYTHONOPTIMIZE=1` and leaves zero `__pycache__` files.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

T_START=$(python3 -B -c 'import time; print(f"{time.time():.6f}")')

echo "=== [0/4] Checking clean tree (no .so/.dylib/.pyc/.tmp/__pycache__) ==="
if find . \( -name '*.so' -o -name '*.dylib' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.tmp' -o -name '__pycache__' \) | grep -q .; then
  echo "FAIL: dirty artifact found in $SCRIPT_DIR"
  find . \( -name '*.so' -o -name '*.dylib' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.tmp' -o -name '__pycache__' \)
  exit 1
fi
echo "OK: clean source/certificate tree."

echo "=== [1/4] Verifying SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/4] Checking -O and PYTHONOPTIMIZE=1 rejection on both exact verifiers ==="
for v in verify_fourier7_allstate.py independent_verify_fourier7_zw.py; do
  if python3 -B -O "$v" certs/cert_fourier7_allstate.json.gz >/dev/null 2>&1; then
    echo "FAIL: $v did NOT reject -O!"
    exit 1
  fi
  if PYTHONOPTIMIZE=1 python3 -B "$v" certs/cert_fourier7_allstate.json.gz >/dev/null 2>&1; then
    echo "FAIL: $v did NOT reject PYTHONOPTIMIZE=1!"
    exit 1
  fi
  echo "  OK: $v rejects both -O and PYTHONOPTIMIZE=1"
done

echo "=== [3/4] Running primary exact verifier (Z[sqrt(-3)] Sylvester; 30 neg ctrls) ==="
python3 -B verify_fourier7_allstate.py certs/cert_fourier7_allstate.json.gz

echo "=== [4/4] Running independent zero-shared-import verifier (Z[w]/Q(w) fwd+rev LDL^dagger) ==="
python3 -B independent_verify_fourier7_zw.py certs/cert_fourier7_allstate.json.gz

python3 -B - "$T_START" <<'PY'
import os, sys, time
dt = time.time() - float(sys.argv[1])
p = os.path.join("certs", "cert_fourier7_allstate.json.gz")
sz = os.path.getsize(p)
print(f"=== ALL PASS: round7/fourier7 verified in {dt:.2f}s (cert={sz} bytes = {sz/1048576:.4f} MiB, 30/30 neg ctrls) ===")
PY
