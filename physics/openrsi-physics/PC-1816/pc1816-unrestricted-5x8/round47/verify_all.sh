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
anchors/PROOF.md
anchors/verify.py
anchors/witnesses.json
blocks/PROOF.md
blocks/counts.txt
blocks/mixed.cpp
blocks/verify.py
copies/PROOF.md
copies/eight/PROOF.md
copies/eight/cases.py
copies/eight/extend.json.gz
copies/eight/extend.py
copies/eight/loss.json.gz
copies/eight/one.json.gz
copies/eight/one.txt
copies/eight/propose.py
copies/eight/verify.py
copies/eight/whole.cpp
copies/enumerate.cpp
copies/five/PROOF.md
copies/five/loss.json.gz
copies/five/propose.py
copies/five/verify.py
copies/five/whole.cpp
copies/verify.py
geometry/PROOF.md
geometry/single.cpp
geometry/verify.py
heavy/PROOF.md
heavy/cover.cpp
heavy/direct.json.gz
heavy/graphs.py
heavy/keys.py
heavy/lift.json.gz
heavy/lift.py
heavy/propose.py
heavy/verify.py
solver.py
test_solver.py
verify_all.sh
../round43/controls/verify.py ../round43/controls/cabello.json ../round43/controls/povm.json
../round43/controls/RIGIDITY.md ../round43/COARSE.md ../round43/SPLITS.md ../round43/support.py
../round44/requirements.txt ../round44/incidence.py ../round44/loss.py ../round44/dual.py
../round44/conditional.py ../round44/phases.py ../round44/PHASES.md
../round44/signed/README.md ../round44/signed/verify.py
../round45/anchors/README.md ../round45/anchors/verify.py ../round45/bounds/PROOF.md
../round45/controls.py ../round45/profile_sat.py ../round45/local/filter.py ../round45/compress.py
../round45/refine.py ../round45/ranks.py ../round45/sweep.py ../round45/transport.py
../round46/anchors/README.md ../round46/anchors/verify.py ../round46/exceptional.py
../round46/local/moments.py ../round46/repeated/CYCLES.md ../round46/repeated/cycles.cpp
../round46/repeated/cycles_verify.py ../round46/repeated/cycles.json.gz
../round46/sparse/PROOF.md ../round46/sparse/structure.py
""".split())
seen = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, path = line.split("  ", 1)
    if path not in expected or path in seen or sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"unexpected file, digest mismatch or duplicate {path}")
    seen.add(path)
if expected != seen:
    raise SystemExit(f"missing from manifest {expected - seen}")
print("PASS",len(seen),"Round 47 file digests")
PY
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
if [[ "$#" -gt 1 || ( "$#" -eq 1 && "$1" != "--quick" ) ]]; then
    echo 'usage: verify_all.sh [--quick|--checksums]' >&2
    exit 2
fi
export WORKERS="${WORKERS:-12}"
"$python_bin" -B ../round45/anchors/verify.py
"$python_bin" -B ../round46/anchors/verify.py
"$python_bin" -B anchors/verify.py
"$python_bin" -B ../round46/sparse/structure.py
"$python_bin" -B geometry/verify.py
"$python_bin" -B blocks/verify.py
"$python_bin" -B heavy/verify.py --workers "$WORKERS"
"$python_bin" -B copies/verify.py
"$python_bin" -B copies/five/verify.py
"$python_bin" -B copies/eight/verify.py --workers "$WORKERS" "$@"
"$python_bin" -B copies/eight/extend.py
echo 'PASS Round 47 exact checks. The unrestricted minimum remains open.'
