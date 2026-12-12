#!/usr/bin/env bash
set -euo pipefail

export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1
export MKL_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

PY="/usr/bin/python3"
if [[ ! -x "$PY" ]]; then
  echo "FATAL: stock $PY not found" >&2
  exit 2
fi

T_START="$("$PY" -B -c 'import time; print(f"{time.time():.6f}")')"

echo "=== [1/7] SHA-256 manifest verification ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/7] Clean-tree & Mach-O / binary check ==="
STRAY="$(find . \( -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.tmp' -o -name '*.so' -o -name '*.dylib' \) -print)"
if [[ -n "$STRAY" ]]; then
  echo "FATAL: forbidden stray artifacts found:" >&2
  echo "$STRAY" >&2
  exit 1
fi
"$PY" -B -c '
import os, sys
MACHO = {b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe"}
for root, _, files in os.walk("."):
    for fn in files:
        p = os.path.join(root, fn)
        with open(p, "rb") as f:
            hdr = f.read(4)
        if hdr in MACHO:
            sys.stderr.write(f"FATAL: Mach-O binary found: {p}\n")
            sys.exit(1)
print("Clean tree & zero Mach-O binaries: OK")
'

echo "=== [3/7] Compressed certificate budget check (<= 50 MiB) ==="
"$PY" -B -c '
import glob, os, sys
fs = sorted(glob.glob("certs/*.json.gz"))
assert len(fs) == 12, f"expected 12 certs, got {len(fs)}"
tot = sum(os.path.getsize(p) for p in fs)
cap = 50 * 1024 * 1024
assert tot <= cap, f"certs total {tot} > {cap}"
print(f"12 compressed certs = {tot:,} B ({tot/1048576:.6f} MiB <= 50.0 MiB): OK")
'

echo "=== [4/7] AST stdlib-only, zero-shared-import & zero-unused-def check ==="
"$PY" -B -c '
import ast, sys
ALLOWED = frozenset({
    "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "random", "sys", "time",
})
for fn in ("verify_c2_sharp_r8.py", "verify_c2_sharp_r8_indep.py"):
    tree = ast.parse(open(fn, "r", encoding="utf-8").read(), filename=fn)
    imps = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imps.add(a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0 and node.module is not None, f"{fn}: relative import forbidden"
            imps.add(node.module.split(".")[0])
    bad = sorted(imps - ALLOWED)
    assert not bad, f"{fn}: non-whitelisted imports {bad}"
    assert "verify_c2_sharp_r8" not in imps and "verify_c2_sharp_r8_indep" not in imps
    defs = [n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
    used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    unused = [d for d in defs if d not in used and d != "main"]
    assert not unused, f"{fn}: unused top-level defs {unused}"
    print(f"  {fn}: imports={sorted(imps)} defs={len(defs)} unused=0 -> OK")
'

echo "=== [5/7] Optimization-flag (-O, PYTHONOPTIMIZE=1) & unknown-flag rejection (6/6) ==="
expect_nonzero() {
  local label="$1"
  shift
  if "$@" >/dev/null 2>&1; then
    echo "FATAL: expected non-zero exit for: $label" >&2
    exit 1
  fi
  echo "  rejected: $label -> OK"
}
expect_nonzero "primary -O" "$PY" -B -O verify_c2_sharp_r8.py
expect_nonzero "primary PYTHONOPTIMIZE=1" env PYTHONOPTIMIZE=1 "$PY" -B verify_c2_sharp_r8.py
expect_nonzero "indep -O" "$PY" -B -O verify_c2_sharp_r8_indep.py
expect_nonzero "indep PYTHONOPTIMIZE=1" env PYTHONOPTIMIZE=1 "$PY" -B verify_c2_sharp_r8_indep.py
expect_nonzero "primary --bogus" "$PY" -B verify_c2_sharp_r8.py --bogus
expect_nonzero "indep --bogus" "$PY" -B verify_c2_sharp_r8_indep.py --bogus

echo "=== [6/7] Primary standalone exact verifier ==="
"$PY" -B verify_c2_sharp_r8.py

echo "=== [7/7] Independent zero-shared-import exact verifier ==="
"$PY" -B verify_c2_sharp_r8_indep.py

STRAY_POST="$(find . \( -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.tmp' \) -print)"
if [[ -n "$STRAY_POST" ]]; then
  echo "FATAL: bytecode/temp files created during verification:" >&2
  echo "$STRAY_POST" >&2
  exit 1
fi

"$PY" -B -c "
import sys, time
elapsed = time.time() - float('$T_START')
print(f'=== ALL ROUND 8 WAVE 2 c2_sharp CHECKS PASSED in {elapsed:.2f}s (budget <= 90.0s) ===')
if elapsed < 0.0 or elapsed > 90.0:
    sys.stderr.write(f'FATAL: elapsed {elapsed:.2f}s outside [0, 90]s budget\n')
    sys.exit(1)
"
