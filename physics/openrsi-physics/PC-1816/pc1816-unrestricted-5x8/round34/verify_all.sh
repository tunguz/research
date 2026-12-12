#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
rows = Path("SHA256SUMS").read_text().splitlines()
paths = set()
for row in rows:
    digest, path = row.split("  ", 1)
    if path in paths or sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Invalid digest or duplicate entry for {path}")
    paths.add(path)
required = {"identities.py", "cover.cpp", "verify_all.sh",
            "near/verify.py", "qubit/verify.py", "moment/verify.py",
            "../round32/structure/verify.py", "../round32/structure/normals.json",
            "../round32/joint/verify.cpp", "../round32/joint/cells.txt"}
if required - paths:
    raise SystemExit(f"Missing dependencies in manifest {required - paths}")
print(f"Verified {len(rows)} file digests including Round 32 dependencies.")
PY
"$python_bin" -B identities.py
"$python_bin" -B near/verify.py
"$python_bin" -B moment/verify.py
"$python_bin" -B qubit/verify.py
"$python_bin" -B ../round32/structure/verify.py
echo 'PASS Round 34, equal top weights, every middle eigenray and 0 <= C <= 1.'
