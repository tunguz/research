#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
expected = set("""
README.md
anchors/README.md
anchors/verify.py
certificate/README.md
certificate/build.py
certificate/distances.json
certificate/distances.py
complete.py
exceptional.py
hunt.py
local/README.md
local/moments.json.gz
local/moments.py
local/replay.py
local/test_moments.py
repeated/CYCLES.md
repeated/PROOF.md
repeated/cycles.cpp
repeated/cycles.json.gz
repeated/cycles_verify.py
repeated/verify.py
runs/completion.json.gz
runs/hunt.json.gz
sparse/PROOF.md
sparse/batch.py
sparse/enumerate.cpp
sparse/fork.json.gz
sparse/long.json.gz
sparse/orbits.py
sparse/propose.py
sparse/structure.py
sparse/verify.py
test_solver.py
verify46.py
verify_all.sh
../round43/controls/verify.py ../round43/controls/cabello.json ../round43/controls/povm.json
../round43/controls/RIGIDITY.md ../round43/COARSE.md ../round43/SPLITS.md ../round43/support.py
../round44/requirements.txt ../round44/incidence.py ../round44/verify.py ../round44/loss.py
../round44/dual.py ../round44/conditional.py ../round44/phases.py ../round44/PHASES.md
../round44/signed/README.md ../round44/signed/verify.py
../round45/anchors/README.md ../round45/anchors/verify.py ../round45/bounds/GRAPHS.md
../round45/runs/sweep.json.gz ../round45/runs/extended.json.gz ../round45/runs/ranks.json.gz
../round45/controls.py ../round45/README.md ../round45/profile_sat.py ../round45/replay.py
../round45/local/filter.py ../round45/compress.py ../round45/refine.py ../round45/ranks.py
../round45/sweep.py ../round45/strengthen.py ../round45/transport.py
""".split())
seen = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, path = line.split("  ", 1)
    if path not in expected or path in seen or sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"unexpected file, digest mismatch or duplicate {path}")
    seen.add(path)
if expected != seen:
    raise SystemExit(f"missing from manifest {expected - seen}")
print("PASS",len(seen),"Round 46 file digests")
PY
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
if [[ "$#" -ne 0 ]]; then echo 'usage: verify_all.sh [--checksums]' >&2; exit 2; fi
workers="${WORKERS:-12}"
"$python_bin" -B ../round45/anchors/verify.py
"$python_bin" -B anchors/verify.py
"$python_bin" -B repeated/verify.py
"$python_bin" -B local/test_moments.py
"$python_bin" -B local/replay.py
"$python_bin" -B certificate/distances.py
"$python_bin" -B verify46.py
"$python_bin" -B repeated/cycles_verify.py --workers "$workers"
"$python_bin" -B sparse/verify.py --workers "$workers"
echo 'PASS Round 46 exact checks. The unrestricted minimum remains open.'
