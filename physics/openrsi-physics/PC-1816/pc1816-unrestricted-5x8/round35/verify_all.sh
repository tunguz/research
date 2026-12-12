#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path

required = {"verify_all.sh", "cover.cpp", "supports.py", "identities/verify.py",
            "low/cells.txt", "low/verify.py", "low/traces.py",
            "main/cells.txt", "main/verify.py", "qubit/verify.py",
            "../round32/structure/verify.py", "../round32/structure/normals.json"}
paths = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, path = line.split("  ", 1)
    if path in paths or sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Invalid digest or duplicate entry for {path}")
    paths.add(path)
if required - paths:
    raise SystemExit(f"Missing dependencies in manifest {required - paths}")
print(f"Verified {len(paths)} file digests including the Round 32 dependencies.")
PY
"$python_bin" -B identities/verify.py
"$python_bin" -B low/verify.py
"$python_bin" -B main/verify.py
"$python_bin" -B qubit/verify.py
"$python_bin" -B ../round32/structure/verify.py
echo 'PASS Round 35, perpendicular type 3 at spectrum (5,6,10)/21, every marginal eigenbasis and all companion bases.'
