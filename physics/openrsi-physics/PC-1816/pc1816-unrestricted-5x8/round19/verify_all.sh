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
"$python_bin" -B star_global/verify.py
"$python_bin" -B star/verify.py
"$python_bin" -B star/real_free.py
"$python_bin" -B pairs/verify.py
"$python_bin" -B pairs/endpoint.py
"$python_bin" -B hesse/verify.py
"$python_bin" -B hesse/tube.py
"$python_bin" -B ../round6/rigidity_c2/verify_c2_4outcome.py
