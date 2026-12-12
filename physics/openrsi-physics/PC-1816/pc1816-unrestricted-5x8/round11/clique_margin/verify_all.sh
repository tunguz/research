#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "=== Round 11 Line 1 (clique_margin) Verification ==="

# 1. Clean-tree hygiene: 0 caches, temps, or compiled binaries (Mach-O / ELF)
BAD_FILES="$(find . -maxdepth 4 \( -name '__pycache__' -o -name '*.pyc' -o -name '*.tmp' -o -name '*.o' -o -name '*.so' -o -name '*.dylib' \))"
if [ -n "$BAD_FILES" ]; then
    echo "FAIL: found forbidden cache/temp/object files: $BAD_FILES"
    exit 1
fi
/usr/bin/python3 -B - <<'PY'
import os, sys
for root, _, files in os.walk("."):
    for fn in files:
        p = os.path.join(root, fn)
        with open(p, "rb") as fh:
            hdr = fh.read(4)
        if hdr in (b"\xcf\xfa\xed\xfe", b"\xce\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\x7fELF"):
            print(f"FAIL: compiled binary found in directory: {p}")
            sys.exit(1)
print("OK: clean tree (0 caches/temps/Mach-O/ELF binaries)")
PY

# 2. SHA-256 manifest verification
shasum -a 256 -c SHA256SUMS

# 3. Static AST hygiene check on verify_clique_margin_r11.py:
#    stdlib-only imports, 0 float literals, 0 float() calls, 0 'and False', 0 unused top-level defs
/usr/bin/python3 -B - <<'PY'
import ast, sys
src = open("verify_clique_margin_r11.py", "r", encoding="utf-8").read()
tree = ast.parse(src, "verify_clique_margin_r11.py")
allowed_imports = {"copy", "decimal", "fractions", "gzip", "itertools", "json", "os", "sys"}
for node in ast.walk(tree):
    if isinstance(node, ast.Import):
        for alias in node.names:
            assert alias.name in allowed_imports, f"forbidden import: {alias.name}"
    elif isinstance(node, ast.ImportFrom):
        assert node.module in allowed_imports, f"forbidden import-from: {node.module}"
    elif isinstance(node, ast.Constant) and isinstance(node.value, float):
        raise AssertionError(f"float literal forbidden at line {node.lineno}: {node.value!r}")
    elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
        raise AssertionError(f"float() call forbidden at line {node.lineno}")
    elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        for v in node.values:
            if isinstance(v, ast.Constant) and v.value is False:
                raise AssertionError(f"dead 'and False' at line {node.lineno}")
# Check all top-level function definitions are referenced
top_defs = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
used_names = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
unused = sorted(top_defs - used_names)
assert not unused, f"unused top-level functions: {unused}"
print(f"OK: AST hygiene passed (stdlib only, 0 floats, 0 'and False', 0 unused defs among {len(top_defs)} funcs)")
PY

# 4. Guard checks: refuse -O, PYTHONOPTIMIZE=1, and unknown CLI flags
if /usr/bin/python3 -B -O verify_clique_margin_r11.py >/dev/null 2>&1; then
    echo "FAIL: verifier accepted -O!"
    exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_clique_margin_r11.py >/dev/null 2>&1; then
    echo "FAIL: verifier accepted PYTHONOPTIMIZE=1!"
    exit 1
fi
if /usr/bin/python3 -B verify_clique_margin_r11.py --bogus >/dev/null 2>&1; then
    echo "FAIL: verifier accepted --bogus!"
    exit 1
fi
echo "OK: 3/3 CLI/optimization guards rejected cleanly"

# 5. Full independent verification
/usr/bin/python3 -B verify_clique_margin_r11.py
echo "=== ALL ROUND 11 LINE 1 CHECKS PASSED ==="
