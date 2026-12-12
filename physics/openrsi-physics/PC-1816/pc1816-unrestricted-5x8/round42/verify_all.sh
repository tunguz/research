#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
required = {
    "verify_all.sh", "region.py", "upper/verify.py", "point/verify.py",
    "main/verify.py", "main/chart.py", "main/cells.txt", "../round41/main/cover.cpp",
    "../round41/main/verify.py", "../round41/main/chart.py",
    "../round37/replay.py", "../round37/strong/supports.py", "../round37/traces.py",
    "../round38/single/verify.py", "../round38/plane/verify.py",
    "../round38/plane/cover.cpp", "../round38/plane/cells.txt",
    "../round38/moment/verify.py", "../round38/moment/supports.py",
    "../round39/cover.cpp", "../round40/upper/verify.py", "../round40/main/verify.py",
    "../round40/main/chart.py", "../round40/main/cells.txt",
}
paths = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if name in paths or sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Invalid digest or duplicate entry for {name}")
    paths.add(name)
if paths != required:
    raise SystemExit(f"Incorrect manifest entries {paths ^ required}")
print("PASS", len(paths), "Round 42 file digests")
PY
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
if [[ "$#" -ne 0 ]]; then echo 'usage: verify_all.sh [--checksums]' >&2; exit 2; fi
"$python_bin" -B region.py --check
"$python_bin" -B main/verify.py --partition
# Round 40 provides both the t >= 3/4 theorem and the taller, narrower strip.
"$python_bin" -B ../round38/single/verify.py
"$python_bin" -B ../round38/plane/verify.py
"$python_bin" -B ../round40/upper/verify.py
"$python_bin" -B ../round40/main/verify.py
"$python_bin" -B upper/verify.py
"$python_bin" -B point/verify.py
"$python_bin" -B main/verify.py
echo 'PASS Round 42 perpendicular type 3, 9.42 <= H <= 10.05, 0 <= M-L <= 1.1, including (20,23,39)/82.'
