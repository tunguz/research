#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "=== [1/5] Tree hygiene check (0 caches / tmp / compiled binaries) ==="
BAD_FILES=$(find "$DIR" \( -name "__pycache__" -o -name "*.pyc" -o -name "*.tmp" -o -name "*.so" -o -name "*.dylib" -o -name "*.o" \) -print)
if [[ -n "$BAD_FILES" ]]; then
  echo "ERROR: prohibited cache/binary files present:" >&2
  echo "$BAD_FILES" >&2
  exit 1
fi
BIN_FILES=$(find "$DIR" -type f -exec file {} + | grep -E "Mach-O|ELF" || true)
if [[ -n "$BIN_FILES" ]]; then
  echo "ERROR: compiled binary detected:" >&2
  echo "$BIN_FILES" >&2
  exit 1
fi
echo "PASS tree hygiene: 0 caches/tmp/binaries."

echo "=== [2/5] SHA-256 manifest verification ==="
shasum -a 256 -c SHA256SUMS

echo "=== [3/5] AST hygiene check on verify_sibling_families_r10.py ==="
/usr/bin/python3 -B - <<'PY'
import ast
p = "verify_sibling_families_r10.py"
tree = ast.parse(open(p, "r", encoding="utf-8").read())
allowed = {"copy", "fractions", "gzip", "hashlib", "itertools", "json", "math", "os", "sys", "time"}
imports = set()
floats = []
float_calls = []
used = set()
for node in ast.walk(tree):
    if isinstance(node, ast.Import):
        for a in node.names:
            imports.add(a.name.split(".")[0])
    elif isinstance(node, ast.ImportFrom):
        if node.module:
            imports.add(node.module.split(".")[0])
    elif isinstance(node, ast.Constant) and type(node.value) is float:
        floats.append((node.lineno, node.value))
    elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
        float_calls.append(node.lineno)
    elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
        used.add(node.id)
top_defs = {n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
unused = sorted(top_defs - used - {"main"})
bad_imp = sorted(imports - allowed)
if bad_imp or floats or float_calls or unused:
    raise SystemExit(f"AST check failed: bad_imp={bad_imp}, floats={floats}, float_calls={float_calls}, unused={unused}")
print(f"PASS AST check: stdlib-only ({len(imports)} mods), 0 float literals, 0 float() calls, 0 unused defs.")
PY

echo "=== [4/5] CLI / optimization refusal guards (3/3) ==="
if /usr/bin/python3 -O -B verify_sibling_families_r10.py >/dev/null 2>&1; then
  echo "ERROR: verifier failed to reject -O" >&2; exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_sibling_families_r10.py >/dev/null 2>&1; then
  echo "ERROR: verifier failed to reject PYTHONOPTIMIZE=1" >&2; exit 1
fi
if /usr/bin/python3 -B verify_sibling_families_r10.py --bogus >/dev/null 2>&1; then
  echo "ERROR: verifier failed to reject --bogus" >&2; exit 1
fi
echo "PASS CLI/optimize guards: 3/3 refused (-O, PYTHONOPTIMIZE=1, --bogus)."

echo "=== [5/5] Full standalone stock-stdlib exact verification ==="
/usr/bin/python3 -B verify_sibling_families_r10.py
echo "ALL CHECKS IN round10/sibling_families/verify_all.sh PASSED."
