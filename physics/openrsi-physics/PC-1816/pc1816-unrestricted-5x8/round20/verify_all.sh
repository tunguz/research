#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
rows = Path("SHA256SUMS").read_text().splitlines()
for row in rows:
    digest, name = row.split("  ", 1)
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Digest mismatch for {name}")
print(f"Verified {len(rows)} file digests.", flush=True)
PY
"$python_bin" -B supports/verify.py
"$python_bin" -B single/verify.py
"$python_bin" -B single/unbiased.py
"$python_bin" -B fork/verify.py
"$python_bin" -B fork/nearby.py
"$python_bin" -B disjoint/verify.py
"$python_bin" -B ../round6/rigidity_c2/verify_c2_4outcome.py
