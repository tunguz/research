#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
compiler="${CXX:-c++}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
rows = Path("SHA256SUMS").read_text().splitlines()
for row in rows:
    digest, path = row.split("  ", 1)
    if sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Digest mismatch for {path}")
print(f"Verified {len(rows)} file digests.", flush=True)
PY
workdir=$(mktemp -d)
trap 'rm -rf "$workdir"' EXIT
"$python_bin" -B structure/verify.py
"$compiler" -std=c++17 -O3 qubit/verify.cpp -o "$workdir/qubit"
"$workdir/qubit"
"$python_bin" -B joint/verify.py
"$python_bin" -B near/verify.py
