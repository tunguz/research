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
    expected, name = row.split("  ", 1)
    if sha256(Path(name).read_bytes()).hexdigest() != expected:
        raise SystemExit(f"wrong file digest: {name}")
print(f"Verified {len(rows)} file digests.", flush=True)
PY
"$python_bin" -B finite9/verify.py
"$python_bin" -B finite9/twist/verify.py
"$python_bin" -B control25/verify.py
"$python_bin" -B control25/double_replacements.py
"$python_bin" -B symmetry25/verify.py
"$python_bin" -B symmetry25/covers.py
"$python_bin" -B bell/verify_bell.py
"$python_bin" -B lift/verify.py
"$python_bin" -B weak_games/verify.py
"$python_bin" -B weak_games/conditional.py
"$python_bin" -B planes/verify.py
