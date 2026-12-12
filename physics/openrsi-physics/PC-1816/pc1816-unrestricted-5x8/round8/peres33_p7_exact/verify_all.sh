#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

PY="/usr/bin/python3"
echo "=== PC-1816 Round 8 Wave 2 (peres33_p7_exact) Sandboxed Exact Replay ==="
"$PY" --version

echo "[1/5] AST stdlib-only, zero-float & zero-unused-def audit on trusted verifiers..."
"$PY" -B -c '
import ast, sys
ALLOWED = {
    "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "sys", "time",
}
for fn in ("verify_peres33_p7_r8.py", "independent_verify_peres33_p7_r8.py"):
    src = open(fn, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=fn)
    top_defs = {}
    used_names = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            top_defs[node.name] = node.lineno
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                mod = a.name.split(".")[0]
                if mod not in ALLOWED:
                    raise SystemExit(f"FORBIDDEN import {mod} in {fn}")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod not in ALLOWED:
                raise SystemExit(f"FORBIDDEN from-import {mod} in {fn}")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise SystemExit(f"FORBIDDEN float literal {node.value!r} at {fn}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id == "float":
                raise SystemExit(f"FORBIDDEN float() reference at {fn}:{node.lineno}")
            used_names.add(node.id)
    unused = [f"{k}:L{v}" for k, v in top_defs.items() if k not in used_names]
    if unused:
        raise SystemExit(f"UNUSED top-level defs in {fn}: {unused}")
print("AST OK: stdlib-only, zero repo imports, zero float literals/calls, zero unused top-level defs.")
'

echo "[2/5] Rejecting -O and PYTHONOPTIMIZE=1 on both verifiers (4 CLI checks)..."
for script in verify_peres33_p7_r8.py independent_verify_peres33_p7_r8.py; do
    if "$PY" -B -O "$script" >/dev/null 2>&1; then
        echo "ERROR: $script accepted -O!" >&2
        exit 1
    fi
    if PYTHONOPTIMIZE=1 "$PY" -B "$script" >/dev/null 2>&1; then
        echo "ERROR: $script accepted PYTHONOPTIMIZE=1!" >&2
        exit 1
    fi
done
echo "CLI optimize-rejection OK (4/4 rejected)."

echo "[3/5] Running primary exact verifier (Bareiss SPD + P1/P2/P3/B1/B2/B3/W1 + 36 neg ctrls)..."
TMP_SUM="$(mktemp /tmp/peres33_p7_summary_check.XXXXXX.json)"
trap 'rm -f "$TMP_SUM"' EXIT
"$PY" -B verify_peres33_p7_r8.py --write-summary "$TMP_SUM"
diff -u results/peres33_p7_exact_summary_r8.json "$TMP_SUM"
echo "Deterministic receipt diff OK (exact byte-for-byte match)."

echo "[4/5] Running independent exact verifier (rev Fraction LDL^T + zero-sym P1 + 3x3 Z[sqrt(2),i] B2 + 16 neg ctrls)..."
"$PY" -B independent_verify_peres33_p7_r8.py

echo "[5/5] Checking SHA256SUMS and directory hygiene..."
shasum -a 256 -c SHA256SUMS
BAD="$(find . \( -name '__pycache__' -o -name '*.pyc' -o -name '*.tmp' -o -name '*.so' -o -name '.DS_Store' \) -print)"
if [ -n "$BAD" ]; then
    echo "ERROR: stray cache/temp files found: $BAD" >&2
    exit 1
fi
echo "=== ALL ROUND 8 WAVE 2 peres33_p7_exact CHECKS PASSED ==="
