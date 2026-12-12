#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
rows = Path("SHA256SUMS").read_text().splitlines()
for row in rows:
    digest, path = row.split("  ", 1)
    if sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Digest mismatch for {path}")
print(f"Verified {len(rows)} file digests.", flush=True)
PY
"$python_bin" -B coherence/marked.py
"$python_bin" -B disks/verify.py
"$python_bin" -B disks/local.py
"$python_bin" -B coherence/high.py
"$python_bin" -B spectrum/verify.py
"$python_bin" -B marginal/verify.py
"$python_bin" -B marginal/joint.py
"$python_bin" -B fifth/verify.py
"$python_bin" -B spectrum/interior.py
