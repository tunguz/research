#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

PY="/usr/bin/python3"
if [ ! -x "$PY" ]; then
  PY="$(command -v python3)"
fi

echo "=== PC-1816 Round 8 (m56_bounds) Sandboxed Exact Replay ==="
"$PY" -B --version

echo "[1/5] AST stdlib-only & zero-float audit on trusted verifiers..."
"$PY" -B -c '
import ast, sys
ALLOWED = {"copy","gzip","hashlib","itertools","json","math","os","re","sys","time","collections","fractions"}
for fn in ("verify_m56_bounds.py", "independent_verify_m56_ldl.py"):
    tree = ast.parse(open(fn, encoding="utf-8").read(), filename=fn)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                assert a.name.split(".")[0] in ALLOWED, (fn, a.name)
        elif isinstance(node, ast.ImportFrom):
            assert node.module and node.module.split(".")[0] in ALLOWED, (fn, node.module)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float", f"{fn}: forbidden float() call at L{node.lineno}"
        elif isinstance(node, ast.Constant) and type(node.value) is float:
            raise AssertionError(f"{fn}: forbidden float literal {node.value!r} at L{node.lineno}")
print("AST OK: stdlib-only, zero repo imports, zero float literals/calls.")
'

echo "[2/5] Rejecting -O and PYTHONOPTIMIZE=1 on both verifiers (4 CLI checks)..."
for script in verify_m56_bounds.py independent_verify_m56_ldl.py; do
  if "$PY" -O -B "$script" >/dev/null 2>&1; then
    echo "FAIL: $script accepted -O!" >&2; exit 1
  fi
  if PYTHONOPTIMIZE=1 "$PY" -B "$script" >/dev/null 2>&1; then
    echo "FAIL: $script accepted PYTHONOPTIMIZE=1!" >&2; exit 1
  fi
done
echo "CLI optimize-rejection OK (4/4 rejected)."

echo "[3/5] Running primary exact verifier (Bareiss + Q[vars] + controls + 42 neg ctrls)..."
TMP_SUM="$(mktemp /tmp/m56_summary_check.XXXXXX.json)"
trap 'rm -f "$TMP_SUM"' EXIT
"$PY" -B verify_m56_bounds.py --write-summary "$TMP_SUM"
diff -u results/m56_exact_summary_r8.json "$TMP_SUM"
echo "Deterministic receipt diff OK (exact byte-for-byte match)."

echo "[4/5] Running independent exact verifier (Fraction LDL^T + 7-minor PSD + trace eval + 15 neg ctrls)..."
"$PY" -B independent_verify_m56_ldl.py

echo "[5/5] Checking SHA256SUMS and directory hygiene..."
shasum -a 256 -c SHA256SUMS
BAD="$(find . \( -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.so' -o -name '*.dylib' -o -name '*.tmp' \) -print)"
if [ -n "$BAD" ]; then
  echo "FAIL: stray cache/binary files found: $BAD" >&2; exit 1
fi
echo "=== ALL ROUND 8 m56_bounds CHECKS PASSED ==="
