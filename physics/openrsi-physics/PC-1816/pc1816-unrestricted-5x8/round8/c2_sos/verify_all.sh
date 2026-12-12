#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

PY="/usr/bin/python3"
if [[ ! -x "$PY" ]]; then
  PY="$(command -v python3)"
fi

T0="$("$PY" -B -c 'import time; print(time.time())')"

echo "=== [1/5] Verifying -O and PYTHONOPTIMIZE=1 rejection on both verifiers ==="
for script in verify_c2_sos_r8.py verify_c2_sos_r8_indep.py; do
  if "$PY" -B -O "$script" >/dev/null 2>&1; then
    echo "FAIL: $script did not reject -O" >&2
    exit 1
  fi
  if PYTHONOPTIMIZE=1 "$PY" -B "$script" >/dev/null 2>&1; then
    echo "FAIL: $script did not reject PYTHONOPTIMIZE=1" >&2
    exit 1
  fi
done
echo "[PASS] Both verifiers reject -O and PYTHONOPTIMIZE=1."

echo ""
echo "=== [2/5] Running primary standalone exact verifier (verify_c2_sos_r8.py) ==="
"$PY" -B verify_c2_sos_r8.py

echo ""
echo "=== [3/5] Running independent zero-shared-import verifier (verify_c2_sos_r8_indep.py) ==="
"$PY" -B verify_c2_sos_r8_indep.py

echo ""
echo "=== [4/5] Checking compressed certificate budget (<= 250 MiB) & directory hygiene ==="
"$PY" -B -c '
import glob, os
certs = sorted(glob.glob("certs/*.json.gz"))
assert len(certs) == 9, f"expected 9 certs, got {len(certs)}"
tot = sum(os.path.getsize(p) for p in certs)
assert tot <= 250 * 1024 * 1024, f"cert budget exceeded: {tot}"
print(f"[PASS] {len(certs)} compressed certs = {tot:,} bytes ({tot/1048576.0:.4f} MiB <= 250 MiB)")
bad = []
for root, dirs, files in os.walk("."):
    for d in dirs:
        if d == "__pycache__":
            bad.append(os.path.join(root, d))
    for f in files:
        if f.endswith((".pyc", ".pyo", ".so", ".dylib", ".tmp")):
            bad.append(os.path.join(root, f))
assert not bad, f"forbidden artifacts present: {bad}"
print("[PASS] Zero __pycache__/bytecode/tmp/shared-lib artifacts.")
'

echo ""
echo "=== [5/5] Verifying SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

"$PY" -B -c "import time; print(f'\n=== ALL ROUND 8 c2_sos CHECKS PASSED in {time.time() - float($T0):.2f}s ===')"
