#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
PY="/usr/bin/python3"

echo "=== [1/5] Tree hygiene check ==="
BAD_FILES=$(find . \( -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.tmp' -o -name '*.bak' -o -name '.DS_Store' \) -print)
if [[ -n "$BAD_FILES" ]]; then
  echo "FAIL: found dirty files:" >&2
  echo "$BAD_FILES" >&2
  exit 1
fi
echo "OK: 0 caches/temp files."

echo "=== [2/5] SHA-256 manifest verification ==="
shasum -a 256 -c SHA256SUMS
EXPECTED_N=$(find . -type f ! -name 'SHA256SUMS' | wc -l | tr -d ' ')
MANIFEST_N=$(wc -l < SHA256SUMS | tr -d ' ')
if [[ "$EXPECTED_N" != "$MANIFEST_N" ]]; then
  echo "FAIL: SHA256SUMS has $MANIFEST_N entries, directory has $EXPECTED_N files." >&2
  exit 1
fi
echo "OK: $MANIFEST_N/$EXPECTED_N files verified against SHA256SUMS."

echo "=== [3/5] AST purity audit (stdlib-only, 0 floats, 0 float(), 0 vacuous 'and False', 0 unused defs) ==="
"$PY" -B - <<'EOF'
import ast, pathlib
src = pathlib.Path("verify_lit_and_paper_r11.py").read_text(encoding="utf-8")
tree = ast.parse(src, filename="verify_lit_and_paper_r11.py")
allowed = {"copy", "fractions", "hashlib", "json", "os", "pathlib", "re", "sys", "time"}
for node in ast.walk(tree):
    if isinstance(node, ast.Import):
        for al in node.names:
            assert al.name.split(".")[0] in allowed, f"Forbidden import: {al.name}"
    elif isinstance(node, ast.ImportFrom):
        assert (node.module or "").split(".")[0] in allowed, f"Forbidden from-import: {node.module}"
    elif isinstance(node, ast.Constant) and isinstance(node.value, float):
        raise AssertionError(f"Float literal forbidden at line {node.lineno}: {node.value}")
    elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
        raise AssertionError(f"Forbidden call {node.func.id}() at line {node.lineno}")
    elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        for v in node.values:
            if isinstance(v, ast.Constant) and v.value is False:
                raise AssertionError(f"Vacuous 'and False' at line {node.lineno}")
defs = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}
unused = defs - used
assert not unused, f"Unused top-level defs: {unused}"
print(f"OK: AST audit passed (stdlib-only, 0 float literals, 0 float()/complex(), 0 vacuous checks, 0/{len(defs)} unused defs).")
EOF

echo "=== [4/5] Guard refusal tests (-O, PYTHONOPTIMIZE=1, --bogus) ==="
if "$PY" -B -O verify_lit_and_paper_r11.py >/dev/null 2>&1; then
  echo "FAIL: -O was not refused!" >&2; exit 1
fi
if PYTHONOPTIMIZE=1 "$PY" -B verify_lit_and_paper_r11.py >/dev/null 2>&1; then
  echo "FAIL: PYTHONOPTIMIZE=1 was not refused!" >&2; exit 1
fi
if "$PY" -B verify_lit_and_paper_r11.py --bogus >/dev/null 2>&1; then
  echo "FAIL: --bogus was not refused!" >&2; exit 1
fi
echo "OK: 3/3 guard refusals (-O, PYTHONOPTIMIZE=1, --bogus) confirmed."

echo "=== [5/5] Exact standalone zero-float verification + 34/34 hostile negative controls ==="
"$PY" -B verify_lit_and_paper_r11.py --selftest
echo "=== ALL CHECKS PASSED ==="
