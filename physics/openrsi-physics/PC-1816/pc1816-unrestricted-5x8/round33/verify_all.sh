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
print(f"Verified {len(rows)} file digests including the lower-band dependencies.", flush=True)
PY
"$python_bin" -B single/verify.py
"$python_bin" -B schur/verify.py
"$python_bin" -B schur/arc.py
"$python_bin" -B paired/verify.py

# The earlier covers settle C <= 9/10 because the middle ray has b_w = 0.
workdir=$(mktemp -d)
trap 'rm -rf "$workdir"' EXIT
"$python_bin" -B ../round32/structure/verify.py
"$compiler" -std=c++17 -O3 ../round32/qubit/verify.cpp -o "$workdir/qubit"
"$workdir/qubit"
echo 'PASS Round 33, symmetric family 0 <= C <= 1 and operator radius 1/840.'
