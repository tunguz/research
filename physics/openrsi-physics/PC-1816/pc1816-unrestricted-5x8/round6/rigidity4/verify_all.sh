#!/usr/bin/env bash
set -euo pipefail

# Standalone sandboxed replay script for PC-1816 Round 6 Track 3 (rigidity4).
# Requires ONLY stock macOS Python 3.9+ (stdlib only), zero network, zero compiled binaries.
# Rejects -O / PYTHONOPTIMIZE and writes zero __pycache__ files.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

T_START=$(python3 -B -c 'import time; print(f"{time.time():.6f}")')

echo "=== [0/5] Checking clean tree (no .so binaries, no __pycache__) ==="
if find . -name '*.so' -o -name '*.dylib' -o -name '__pycache__' | grep -q .; then
  echo "FAIL: found compiled binary or __pycache__ in $SCRIPT_DIR"
  find . -name '*.so' -o -name '*.dylib' -o -name '__pycache__'
  exit 1
fi
echo "OK: clean source/certificate directory."

echo "=== [1/5] Verifying SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/5] Checking python3 -B -O rejection on all 3 exact verifiers ==="
for v in verify_hesse_b3_wide.py verify_real_cabello.py verify_mub3_global.py; do
  if python3 -B -O "$v" >/dev/null 2>&1; then
    echo "FAIL: $v did NOT reject -O!"
    exit 1
  fi
  echo "  OK: $v rejects -O"
done

echo "=== [3/5] Running verify_hesse_b3_wide.py (Thms B-R6, A-R6, P-R6; 14 neg ctrls) ==="
python3 -B verify_hesse_b3_wide.py certs/cert_b3_g14_sos.json.gz

echo "=== [4/5] Running verify_real_cabello.py (true O_Cabello 3D/4D + 5D R5_zy; 16 neg ctrls) ==="
python3 -B verify_real_cabello.py certs/cert_real_cabello_global.json.gz certs/cert_real_r5_zy.json.gz

echo "=== [5/5] Running verify_mub3_global.py (5D C5_d_SO3 + full 6D C6_U3; 21 neg ctrls) ==="
python3 -B verify_mub3_global.py certs/cert_mub3_c5_global.json.gz certs/cert_mub3_c6_global.json.gz

python3 -B - "$T_START" <<'PY'
import os, sys, time
t0 = float(sys.argv[1])
dt = time.time() - t0
cert_dir = "certs"
total_bytes = sum(
    os.path.getsize(os.path.join(cert_dir, fn))
    for fn in os.listdir(cert_dir)
    if fn.endswith(".json.gz")
)
print(f"=== ALL PASS: round6/rigidity4 verified in {dt:.2f}s (certs={total_bytes} bytes = {total_bytes/1048576:.2f} MiB, 51/51 neg ctrls) ===")
PY
