#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "=== [1/4] Tree Hygiene Check ==="
BAD_FILES="$(find "$DIR" -maxdepth 4 \( -name "__pycache__" -o -name "*.pyc" -o -name "*.pyo" -o -name "*.tmp" -o -name "*.o" -o -name "*.so" -o -name "*.dylib" \))"
if [ -n "$BAD_FILES" ]; then
    echo "FAIL: forbidden cache/temp/library files found:"
    echo "$BAD_FILES"
    exit 1
fi
BIN_HITS="$(find "$DIR" -type f -exec file -b {} + | grep -E "Mach-O|ELF" || true)"
if [ -n "$BIN_HITS" ]; then
    echo "FAIL: compiled binary found in $DIR:"
    echo "$BIN_HITS"
    exit 1
fi
echo "OK: 0 caches, 0 temp files, 0 compiled binaries."

echo "=== [2/4] SHA-256 Integrity Check ==="
shasum -a 256 -c SHA256SUMS

echo "=== [3/4] AST Policy Audit (stdlib-only, 0 float literals, 0 float(), 0 'and False', 0 unused defs) ==="
/usr/bin/python3 -B - <<'PY'
import ast, os, sys

path = "verify_two_axis_m4_r11.py"
with open(path, "r", encoding="utf-8") as fh:
    src = fh.read()
tree = ast.parse(src, filename=path)

allowed_stdlib = {
    "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "sys", "time",
}
imports = set()
float_lits = []
float_refs = []
and_false = []

for node in ast.walk(tree):
    if isinstance(node, ast.Import):
        for al in node.names:
            imports.add(al.name.split(".")[0])
    elif isinstance(node, ast.ImportFrom):
        if node.module:
            imports.add(node.module.split(".")[0])
    elif isinstance(node, ast.Constant) and isinstance(node.value, float):
        float_lits.append((node.lineno, node.value))
    elif isinstance(node, ast.Name) and node.id == "float":
        float_refs.append(node.lineno)
    elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        for v in node.values:
            if isinstance(v, ast.Constant) and v.value is False:
                and_false.append(node.lineno)

bad_imp = imports - allowed_stdlib
if bad_imp:
    sys.exit(f"FAIL: disallowed imports: {sorted(bad_imp)}")
if float_lits:
    sys.exit(f"FAIL: float literals found: {float_lits[:5]}")
if float_refs:
    sys.exit(f"FAIL: float Name refs found at lines: {float_refs[:5]}")
if and_false:
    sys.exit(f"FAIL: vacuous 'and False' found at lines: {and_false[:5]}")

top_defs = []
for node in tree.body:
    if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
        top_defs.append((node.name, node.lineno))

name_counts = {}
for node in ast.walk(tree):
    if isinstance(node, ast.Name):
        name_counts[node.id] = name_counts.get(node.id, 0) + 1
    elif isinstance(node, ast.Attribute):
        name_counts[node.attr] = name_counts.get(node.attr, 0) + 1

unused = [f"{n}@L{ln}" for n, ln in top_defs if n != "main" and name_counts.get(n, 0) == 0]
if unused:
    sys.exit(f"FAIL: unused top-level defs: {unused}")

print(f"OK: stdlib={sorted(imports)}, float_lits=0, float_refs=0, and_false=0, unused_defs=0, top_defs={len(top_defs)}")
PY

echo "=== [4/4] CLI/Optimize Guard Refusal (3/3) & Full Exact Verification ==="
if /usr/bin/python3 -B -O verify_two_axis_m4_r11.py >/dev/null 2>&1; then
    echo "FAIL: verifier accepted -O"
    exit 1
fi
if PYTHONOPTIMIZE=1 /usr/bin/python3 -B verify_two_axis_m4_r11.py >/dev/null 2>&1; then
    echo "FAIL: verifier accepted PYTHONOPTIMIZE=1"
    exit 1
fi
if /usr/bin/python3 -B verify_two_axis_m4_r11.py --bogus >/dev/null 2>&1; then
    echo "FAIL: verifier accepted --bogus"
    exit 1
fi
echo "OK: 3/3 CLI/optimize guards refused (-O, PYTHONOPTIMIZE=1, --bogus)."

/usr/bin/python3 -B verify_two_axis_m4_r11.py
