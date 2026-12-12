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
"$py" -B band/verify.py
"$py" -B tilted/verify.py
"$py" -B one_plane/verify.py
"$py" -B structure/verify.py
"$py" -B interior/verify.py
"$py" -B ../round23/planar/verify.py
"$py" -B ../round23/fifth/verify.py
