#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path

required = {"verify_all.sh", "chart.py", "replay.py", "cover.cpp", "spectra.py",
            "strong/supports.py", "traces.py", "low/cells.txt", "low/verify.py",
            "main/cells.txt", "main/verify.py", "../round36/qubit/verify.py",
            "../round36/cover.cpp", "../round36/structure/verify.py",
            "../round36/structure/forms.json"}
paths = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, path = line.split("  ", 1)
    if path in paths or sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Invalid digest or duplicate entry for {path}")
    paths.add(path)
if required - paths:
    raise SystemExit(f"Missing dependencies in manifest {required - paths}")
print(f"Verified {len(paths)} file digests for Round 37.")
PY
"$python_bin" -B spectra.py
"$python_bin" -B ../round36/qubit/verify.py
"$python_bin" -B ../round36/structure/verify.py
"$python_bin" -B main/verify.py
"$python_bin" -B low/verify.py
echo 'PASS Round 37, perpendicular type 3 for all eigenbases at determinant-300 radius 1/20, including trace-one radius 1/562.'
