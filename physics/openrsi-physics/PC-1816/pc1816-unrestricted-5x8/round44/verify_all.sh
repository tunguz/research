#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
expected = set("""
README.md PHASES.md requirements.txt
incidence.py collect.py hunt.py phases.py loss.py dual.py conditional.py
certificates.json.gz conditional.json.gz verify.py verify_all.sh test_incidence.py
fixed/README.md fixed/verify.py fixed/generate.py fixed/mixtures.json
signed/README.md signed/verify.py bounds/PROOF.md bounds/verify.py
runs/duals-4x11-c4.json.gz runs/duals-5x8-c3.json.gz
../round43/controls/cabello.json ../round43/controls/povm.json
../round43/bench/f25.json ../round43/bench/f9_null.json ../round43/bench/f9_unit.json
../round43/SPLITS.md ../round43/controls/RIGIDITY.md
""".split())
for shape in ("4x11","5x8","6x7"):
    expected.add(f"runs/{shape}-c9-nolex.json")
    for cap in (3,4,9):
        expected.add(f"runs/{shape}-c{cap}.json")
        expected.add(f"runs/hunt-{shape}-c{cap}.json.gz")
seen = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, path = line.split("  ", 1)
    if path not in expected or path in seen or sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"unexpected file, digest mismatch or duplicate {path}")
    seen.add(path)
if expected != seen:
    raise SystemExit(f"missing from manifest {expected - seen}")
print("PASS",len(seen),"Round 44 file digests")
PY
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
if [[ "$#" -ne 0 ]]; then echo 'usage: verify_all.sh [--checksums]' >&2; exit 2; fi
"$python_bin" -B fixed/verify.py
"$python_bin" -B signed/verify.py
"$python_bin" -B bounds/verify.py
"$python_bin" -B verify.py
echo 'PASS Round 44 exact checks. The unrestricted minimum remains open.'
