#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
PY="/usr/bin/python3"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE

echo "=== [1/6] SHA-256 manifest verification ==="
shasum -a 256 -c SHA256SUMS

echo "=== [2/6] Tree hygiene (no caches, temps, or binaries) & size <= 150 MiB ==="
if find . \( -name "__pycache__" -o -name "*.pyc" -o -name "*.pyo" -o -name "*.tmp" -o -name "*.so" -o -name "*.dylib" \) | grep -q .; then
    echo "ERROR: Forbidden cache/temp/shared-object artifact found!"
    exit 1
fi
BAD_BIN=$("$PY" -B -c '
import os
bad = []
for root, _, files in os.walk("."):
    for fn in files:
        p = os.path.join(root, fn)
        with open(p, "rb") as fh:
            hdr = fh.read(4)
        if hdr in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xca\xfe\xba\xbe", b"\xce\xfa\xed\xfe", b"\x7fELF"):
            bad.append(p)
print("\n".join(bad))
')
if [ -n "$BAD_BIN" ]; then
    echo "ERROR: Binary executable found: $BAD_BIN"
    exit 1
fi
SIZE_KB=$(du -sk . | awk '{print $1}')
echo "Directory size: ${SIZE_KB} KiB (budget <= 153600 KiB)"
if [ "$SIZE_KB" -gt 153600 ]; then
    echo "ERROR: Size budget exceeded!"
    exit 1
fi

echo "=== [3/6] AST check: stdlib-only imports, 0 float literals, 0 and-False, 0 unused top-level defs ==="
"$PY" -B -c '
import ast, sys
src = open("verify_family_allstate_r11.py", "r", encoding="utf-8").read()
tree = ast.parse(src, filename="verify_family_allstate_r11.py")
allowed = set(sys.stdlib_module_names) if hasattr(sys, "stdlib_module_names") else {
    "copy", "fractions", "gzip", "hashlib", "itertools", "json", "math", "os", "sys", "time"
}
for node in ast.walk(tree):
    if isinstance(node, ast.Import):
        for al in node.names:
            mod = al.name.split(".")[0]
            assert mod in allowed, f"Non-stdlib import: {mod}"
    elif isinstance(node, ast.ImportFrom):
        assert node.level == 0 and node.module is not None, "Relative import forbidden"
        mod = node.module.split(".")[0]
        assert mod in allowed, f"Non-stdlib import: {mod}"
    elif isinstance(node, ast.Constant) and type(node.value) is float:
        raise AssertionError(f"Float literal forbidden at line {node.lineno}: {node.value!r}")
    elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        for v in node.values:
            if isinstance(v, ast.Constant) and v.value is False:
                raise AssertionError(f"Forbidden and-False dead branch at line {node.lineno}")
top_defs = {n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
used = set()
for node in ast.walk(tree):
    if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
        used.add(node.id)
unused = sorted(top_defs - used)
assert not unused, f"Unused top-level defs: {unused}"
print(f"AST PASS: stdlib-only imports, 0 float literals, 0 and-False, {len(top_defs)} top-level defs, 0 unused.")
'

echo "=== [4/6] Flag & PYTHONOPTIMIZE refusal checks ==="
if "$PY" -O -B verify_family_allstate_r11.py >/dev/null 2>&1; then
    echo "ERROR: -O flag was not refused!"
    exit 1
fi
if PYTHONOPTIMIZE=1 "$PY" -B verify_family_allstate_r11.py >/dev/null 2>&1; then
    echo "ERROR: PYTHONOPTIMIZE=1 was not refused!"
    exit 1
fi
if "$PY" -B verify_family_allstate_r11.py --bogus-flag >/dev/null 2>&1; then
    echo "ERROR: Unknown CLI argument was not refused!"
    exit 1
fi
echo "Refusal checks PASS (-O, PYTHONOPTIMIZE=1, --bogus-flag)."

echo "=== [5/6] Full standalone stock python3 exact zero-float replay (<= 90s budget) ==="
T0=$("$PY" -B -c 'import time; print(time.time())')
"$PY" -B verify_family_allstate_r11.py
T1=$("$PY" -B -c 'import time; print(time.time())')
ELAPSED=$("$PY" -B -c "t = $T1 - $T0; assert t <= 90.0, f'Exceeded 90s budget: {t:.2f}s'; print(f'{t:.2f}')")
echo "Exact replay elapsed: ${ELAPSED}s (budget <= 90s)"

echo "=== [6/6] ALL round11/family_allstate CHECKS PASSED ==="
