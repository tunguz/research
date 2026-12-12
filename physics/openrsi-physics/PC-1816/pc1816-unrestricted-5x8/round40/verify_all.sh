#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
required = {
    "verify_all.sh", "region.py", "../round39/cover.cpp", "main/chart.py",
    "main/verify.py", "main/cells.txt", "point/verify.py", "point/cells.txt", "upper/verify.py",
    "../round37/replay.py", "../round37/strong/supports.py", "../round37/traces.py",
    "../round38/single/verify.py", "../round38/plane/verify.py",
    "../round38/plane/cover.cpp", "../round38/plane/cells.txt",
}
paths = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if name in paths or sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Invalid digest or duplicate entry for {name}")
    paths.add(name)
if paths != required:
    raise SystemExit(f"Incorrect manifest entries {paths ^ required}")
print("PASS", len(paths), "Round 40 file digests")
PY
"$python_bin" -B region.py --check
# Recheck the old population bound and the stronger conditional coupling bound.
"$python_bin" -B ../round38/single/verify.py
"$python_bin" -B ../round38/plane/verify.py
"$python_bin" -B point/verify.py
"$python_bin" -B upper/verify.py
"$python_bin" -B main/verify.py
echo 'PASS Round 40 perpendicular type 3 exclusions, including (19,21,37)/77.'
