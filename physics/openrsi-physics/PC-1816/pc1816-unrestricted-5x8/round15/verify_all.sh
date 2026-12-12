#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
records = Path("SHA256SUMS").read_text().splitlines()
for record in records:
    expected, name = record.split("  ", 1)
    if sha256(Path(name).read_bytes()).hexdigest() != expected:
        raise SystemExit(f"wrong file digest: {name}")
print(f"Verified {len(records)} file digests.", flush=True)
PY
"$python_bin" -B marginals/verify.py
"$python_bin" -B interior/verify.py
"$python_bin" -B pairs/verify.py
"$python_bin" -B pairs/maximal/verify.py
"$python_bin" -B cells/verify_cells.py
"$python_bin" -B global/verify_clique.py
