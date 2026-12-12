#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
py="${PYTHON:-python3}"
"$py" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
rows = Path("SHA256SUMS").read_text().splitlines()
for row in rows:
    digest, path = row.split("  ", 1)
    if sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Digest mismatch for {path}")
print(f"Verified {len(rows)} file digests.", flush=True)
PY
"$py" -B pauli/verify.py
"$py" -B arcs/verify.py
"$py" -B arcs/robust/verify.py
"$py" -B arcs/latitude/verify.py
"$py" -B sandwich/verify.py
"$py" -B fifth/verify.py
"$py" -B fifth/column.py
"$py" -B support/verify.py
"$py" -B planar/verify.py
"$py" -B planar/tilts.py
"$py" -B planar/columns.py
"$py" -B ../round22/endpoint/verify.py
"$py" -B ../round17/type39/verify.py
"$py" -B ../round7/t5_step6/verify_universal_section1.py
