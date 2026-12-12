#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from pathlib import Path
from hashlib import sha256
required={"verify_all.sh", "region.py", "plane/verify.py", "plane/cover.cpp", "plane/cells.txt",
          "strong/verify.py", "single/verify.py", "spectra/verify.py", "moment/verify.py",
          "moment/cover.cpp", "moment/cells.txt", "moment/supports.py", "../round37/traces.py"}
paths=set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest,name=line.split("  ",1)
    if name in paths or sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit(f"Invalid digest or duplicate entry for {name}")
    paths.add(name)
if paths!=required:
    raise SystemExit(f"Incorrect manifest entries {paths ^ required}")
print("PASS",len(paths),"Round 38 file digests")
PY
"$python_bin" -B single/verify.py
"$python_bin" -B strong/verify.py
"$python_bin" -B plane/verify.py
"$python_bin" -B spectra/verify.py
"$python_bin" -B moment/verify.py
"$python_bin" -B region.py --check
echo 'PASS Round 38 spectral and marginal exclusions for perpendicular type 3.'
