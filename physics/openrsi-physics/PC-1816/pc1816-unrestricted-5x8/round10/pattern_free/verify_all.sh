#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "=== round10/pattern_free verify_all.sh ==="

# 1. Clean tree check (no caches, temps, or compiled binaries)
BAD=$(find . \( -name "__pycache__" -o -name "*.pyc" -o -name "*.pyo" -o -name "*.tmp" -o -name "*.so" -o -name "*.dylib" -o -name ".DS_Store" \) | head -n 5)
if [ -n "$BAD" ]; then
  echo "FAIL: stray files found: $BAD" >&2
  exit 1
fi
BIN=$(find . -type f -exec file {} + | grep -E "Mach-O|ELF" | head -n 5 || true)
if [ -n "$BIN" ]; then
  echo "FAIL: compiled binary found: $BIN" >&2
  exit 1
fi
echo "Tree hygiene OK: 0 caches/temps/Mach-O/ELF binaries"

# 2. Verify SHA256SUMS
shasum -a 256 -c SHA256SUMS

# 3. Verify AST hygiene (stdlib-only, zero float literals / float() calls, zero unused defs, zero 'and False')
/usr/bin/python3 -B - <<'PY'
import ast, sys
src = open("verify_pattern_free_r10.py", "r", encoding="utf-8").read()
assert "and False" not in src, "vacuous 'and False' forbidden"
tree = ast.parse(src)
allowed = set(sys.builtin_module_names) | {
    "copy", "decimal", "fractions", "itertools", "json", "os", "sys", "time"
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

# 4. Verify -O, PYTHONOPTIMIZE=1, and --bogus CLI refusal (3/3)
if /usr/bin/python3 -B -O verify_pattern_free_r10.py >/dev/null 2>&1; then
  echo "FAIL: -O was not rejected" >&2
  exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_pattern_free_r10.py >/dev/null 2>&1; then
  echo "FAIL: PYTHONOPTIMIZE=1 was not rejected" >&2
  exit 1
fi
if /usr/bin/python3 -B verify_pattern_free_r10.py --bogus >/dev/null 2>&1; then
  echo "FAIL: --bogus was not rejected" >&2
  exit 1
fi
echo "Flag & CLI guards OK: -O, PYTHONOPTIMIZE=1, and --bogus rejected (3/3)"

# 5. Run standalone exact stdlib verifier
/usr/bin/python3 -B verify_pattern_free_r10.py

echo "=== ALL round10/pattern_free CHECKS PASSED ==="
