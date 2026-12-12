#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

PY="/usr/bin/python3"

echo "=== [1/5] Tree hygiene check ==="
BAD=$(find . \( -name "__pycache__" -o -name "*.pyc" -o -name "*.pyo" -o -name "*.so" -o -name "*.dylib" -o -name "*.o" -o -name "*.tmp" -o -name ".DS_Store" \) -print)
if [ -n "$BAD" ]; then
    echo "FAIL: Forbidden cache/binary artifacts found:"
    echo "$BAD"
    exit 1
fi
echo "PASS: 0 caches/binaries/temp files."

echo "=== [2/5] SHA256SUMS integrity check ==="
shasum -a 256 -c SHA256SUMS

echo "=== [3/5] AST audit of verify_order5_m6_r11.py (0 floats, 0 float(), 0 'and False', 0 unused defs) ==="
"$PY" -B -c '
import ast, sys
with open("verify_order5_m6_r11.py", "r", encoding="utf-8") as f:
    src = f.read()
tree = ast.parse(src, filename="verify_order5_m6_r11.py")
floats = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
float_calls = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"]
and_false = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And) and any(isinstance(v, ast.Constant) and v.value is False for v in n.values)]
top_defs = {n.name: n.lineno for n in tree.body if isinstance(n, ast.FunctionDef)}
used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}
unused = sorted(k for k in top_defs if k not in used and k != "main")
if floats or float_calls or and_false or unused:
    print("FAIL AST:", {"floats": floats, "float_calls": float_calls, "and_false": and_false, "unused": unused})
    sys.exit(1)
print(f"PASS AST: 0 float literals, 0 float() calls, 0 and-False, {len(top_defs)} top-level defs, 0 unused.")
'

echo "=== [4/5] Refusal guards (-O, PYTHONOPTIMIZE=1, --bogus) ==="
if "$PY" -B -O verify_order5_m6_r11.py >/dev/null 2>&1; then
    echo "FAIL: verifier did not refuse -O"; exit 1
fi
if PYTHONOPTIMIZE=1 "$PY" -B verify_order5_m6_r11.py >/dev/null 2>&1; then
    echo "FAIL: verifier did not refuse PYTHONOPTIMIZE=1"; exit 1
fi
if "$PY" -B verify_order5_m6_r11.py --bogus >/dev/null 2>&1; then
    echo "FAIL: verifier did not refuse --bogus"; exit 1
fi
echo "PASS: 3/3 refusal guards (-O, PYTHONOPTIMIZE=1, --bogus)."

echo "=== [5/5] Stock Python 3.9.6 zero-float replay ==="
"$PY" -B verify_order5_m6_r11.py

echo "=== ALL round11/order5_m6 CHECKS PASSED ==="
