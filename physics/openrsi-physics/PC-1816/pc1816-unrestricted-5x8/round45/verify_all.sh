#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
expected = set("""
README.md verify_all.sh controls.py compress.py profile_sat.py refine.py ranks.py
replay.py strengthen.py sweep.py test_solver.py transport.py
anchors/README.md anchors/verify.py bounds/PROOF.md bounds/verify.py bounds/GRAPHS.md
bounds/graphs.py local/README.md local/filter.py local/test_local.py local/census.py
runs/sweep.json.gz runs/ranks.json.gz runs/loss.json.gz runs/extra.json.gz
runs/extended.json.gz
../round44/PHASES.md ../round44/incidence.py ../round44/verify.py ../round44/phases.py
../round44/loss.py ../round44/dual.py ../round44/conditional.py ../round44/requirements.txt
../round44/signed/verify.py ../round44/signed/README.md
../round43/controls/verify.py ../round43/controls/cabello.json ../round43/controls/povm.json
../round43/controls/RIGIDITY.md ../round43/REALIZE.md ../round43/SPLITS.md ../round43/support.py
""".split())
seen = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, path = line.split("  ", 1)
    if path not in expected or path in seen or sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"unexpected file, digest mismatch or duplicate {path}")
    seen.add(path)
if expected != seen:
    raise SystemExit(f"missing from manifest {expected - seen}")
print("PASS",len(seen),"Round 45 file digests")
PY
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
if [[ "$#" -ne 0 ]]; then echo 'usage: verify_all.sh [--checksums]' >&2; exit 2; fi
"$python_bin" -B ../round44/signed/verify.py
"$python_bin" -B anchors/verify.py
"$python_bin" -B bounds/verify.py
"$python_bin" -B bounds/graphs.py
"$python_bin" -B local/census.py
"$python_bin" -B local/test_local.py
"$python_bin" -B controls.py
"$python_bin" -B replay.py
echo 'PASS Round 45 exact checks. The unrestricted minimum remains open.'
