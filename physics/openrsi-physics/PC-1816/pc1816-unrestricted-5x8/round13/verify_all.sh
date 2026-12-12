#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python_bin="${PYTHON:-python3}"
base=order5_h51

"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path

records = Path("SHA256SUMS").read_text().splitlines()
for line in records:
    digest, name = line.split("  ", 1)
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"SHA-256 mismatch: {name}")
print(f"Verified {len(records)} file digests for round thirteen and its archived inputs.", flush=True)
PY

"$python_bin" -B "$base/points/verify_graphs.py"
"$python_bin" -B "$base/grid/verify_grid.py" --jobs "${POINT_JOBS:-4}"
"$python_bin" -B "$base/points/optimizer/verify.py"
"$python_bin" -B "$base/check_results.py"
"$python_bin" -B "$base/boxes/verify_local.py"
"$python_bin" -B "$base/fourier/verify_capacity.py"
"$python_bin" -B "$base/boxes/verify_boxes.py"
echo "Round 13 pointwise maxima, neighbourhoods and both parameter partitions verified."
