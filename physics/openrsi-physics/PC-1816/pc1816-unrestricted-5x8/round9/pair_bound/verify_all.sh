#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "=== round9/pair_bound verify_all.sh ==="

# 1. Clean tree check (no caches, temps, or binaries)
BAD=$(find . \( -name "__pycache__" -o -name "*.pyc" -o -name "*.pyo" -o -name "*.tmp" -o -name "*.so" -o -name "*.dylib" -o -name ".DS_Store" \) | head -n 5)
if [ -n "$BAD" ]; then
  echo "FAIL: stray files found: $BAD" >&2
  exit 1
fi

# 2. Verify SHA256SUMS
shasum -a 256 -c SHA256SUMS

# 3. Verify AST hygiene (stdlib-only, zero float literals / float() calls, zero unused top-level defs)
/usr/bin/python3 -B - <<'PY'
import ast, sys
src = open("verify_pair_bound_r9.py", "r", encoding="utf-8").read()
tree = ast.parse(src)
allowed = set(sys.builtin_module_names) | {
    "copy", "gzip", "itertools", "json", "math", "os", "sys", "time", "collections", "fractions"
}
for node in ast.walk(tree):
    if isinstance(node, ast.Import):
        for a in node.names:
            assert a.name.split(".")[0] in allowed, f"disallowed import: {a.name}"
    elif isinstance(node, ast.ImportFrom):
        assert node.module and node.module.split(".")[0] in allowed, f"disallowed import from: {node.module}"
    elif isinstance(node, ast.Constant) and isinstance(node.value, float):
        raise AssertionError(f"float literal forbidden: {node.value!r}")
    elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
        raise AssertionError("float() call forbidden")
defs = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}
unused = [d for d in defs if d != "main" and d not in used]
assert not unused, f"unused top-level defs: {unused}"
print(f"AST hygiene OK: {len(defs)} top-level defs, 0 unused, 0 floats, stdlib-only")
PY

# 4. Verify -O and PYTHONOPTIMIZE=1 rejection
if /usr/bin/python3 -B -O verify_pair_bound_r9.py >/dev/null 2>&1; then
  echo "FAIL: -O was not rejected" >&2
  exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_pair_bound_r9.py >/dev/null 2>&1; then
  echo "FAIL: PYTHONOPTIMIZE=1 was not rejected" >&2
  exit 1
fi
echo "Flag guards OK: -O and PYTHONOPTIMIZE=1 rejected (2/2)"

# 5. Run standalone exact stdlib verifier
/usr/bin/python3 -B verify_pair_bound_r9.py

echo "=== ALL round9/pair_bound CHECKS PASSED ==="
