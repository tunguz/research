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
"$python_bin" -B joint/verify.py
"$python_bin" -B spectra/verify.py
"$python_bin" -B spectra/word.py
"$python_bin" -B geometry/reference.py
"$python_bin" -B geometry/phases.py
"$python_bin" -B endpoint/verify.py
"$python_bin" -B endpoint/free_fifth.py
"$python_bin" -B ../round17/type39/verify.py
"$python_bin" -B ../round7/t5_step6/verify_universal_section1.py
