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
"$python_bin" -B ../round20/supports/verify.py
"$python_bin" -B joint/verify.py
"$python_bin" -B joint/profiles.py
"$python_bin" -B strata/verify.py
"$python_bin" -B strata/cover.py
"$python_bin" -B disjoint/unbiased.py
"$python_bin" -B ../round20/disjoint/verify.py
"$python_bin" -B orbit/verify.py
"$python_bin" -B orbit/double.py
"$python_bin" -B ../round6/rigidity_c2/verify_c2_4outcome.py
