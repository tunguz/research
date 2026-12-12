#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python_bin="${PYTHON:-python3}"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
"$python_bin" -B - <<'PY'
from pathlib import Path
from hashlib import sha256
records=Path("SHA256SUMS").read_text().splitlines()
for record in records:
    wanted,name=record.split("  ",1)
    if sha256(Path(name).read_bytes()).hexdigest()!=wanted:
        raise SystemExit(f"wrong file digest: {name}")
print(f"Verified {len(records)} file digests.", flush=True)
PY
"${CXX:-c++}" -std=c++17 -O3 refinement/refine.cpp -o "$scratch/refine"
"$scratch/refine" 20 "$scratch/depth20.txt"
"$scratch/refine" 26 "$scratch/depth26.txt"
"$python_bin" -B refinement/verify_baseline.py
"$python_bin" -B words/verify.py --jobs "${POINT_JOBS:-8}" --emit "$scratch/words.txt"
"$python_bin" -B supplement/verify.py --jobs "${POINT_JOBS:-8}" --emit "$scratch/supplement.txt"
"$python_bin" -B obstructions/verify.py
"$python_bin" -B structure/verify_weighted.py
"$python_bin" -B mixed_example/verify_mixed.py
"$python_bin" -B residual_witness/verify.py
"$python_bin" -B anchor_clique/verify_anchor.py
"$python_bin" -B coverage.py "$scratch/depth20.txt" "$scratch/depth26.txt" "$scratch/words.txt" \
    obstructions/regions.json structure/regions.json mixed_example/regions.json anchor_clique/regions.json \
    --additional-words "$scratch/supplement.txt" --receipt coverage.json --export-residual "$scratch/residual.json.gz"
"$python_bin" -B - "$scratch/residual.json.gz" <<'PY'
from pathlib import Path
import gzip,sys
if gzip.decompress(Path(sys.argv[1]).read_bytes())!=gzip.decompress(Path("residual.json.gz").read_bytes()):
    raise SystemExit("exported residual differs")
print("Round 14 checked all-state exclusions, exact residual volume and the residual export.")
PY
