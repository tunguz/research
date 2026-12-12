#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
required = set("""
README.md COARSE.md REALIZE.md SEVEN.md SPLITS.md
coarse.py realize.py reconstruct.py requirements.txt seven.py solve.py splits.py support.py
test_coarse.py test_realize.py test_support.py verify_all.sh
examples/six.json examples/seven.json
controls/README.md controls/RIGIDITY.md controls/cabello.json controls/cabello_rays.json
controls/povm.json controls/povm_rays.json controls/rigidity.py controls/verify.py
bench/README.md bench/core.json bench/f25.json bench/f9_unit.json bench/f9_null.json bench/verify.py
runs/4x11.json runs/5x8.json runs/6x7.json
runs/4x11-pairs.json runs/5x8-pairs.json runs/6x7-pairs.json
../round16/bell/duals.json.gz ../round16/control25/verify.py ../round16/finite9/geometry.py
../round16/finite9/twist/zeros.json ../round16/finite9/twist/normalized_zeros.json
../round17/cores/classes.json.gz ../round17/conditional/certificates.json.gz
../round17/conditional/verify.py
../../pc1816-agent-kit/projective/control-game.json
../../pc1816-variable-state/certificates/short.json
../../pc1816-variable-state/verify_short.py
../../pc1816-variable-state/dual/check_dual.py
../../pc1816-variable-state/dual/check_private_bound.py
../../pc1816-variable-state/projective/control-game.json
../../pc1816-variable-state/projective/verify.py
""".split())
paths = set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if name not in required or name in paths or sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Invalid digest or unexpected entry for {name}")
    paths.add(name)
if paths != required:
    raise SystemExit(f"Missing manifest entries {required - paths}")
print("PASS", len(paths), "Round 43 file digests")
PY
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
if [[ "$#" -ne 0 ]]; then echo 'usage: verify_all.sh [--checksums]' >&2; exit 2; fi
"$python_bin" -B controls/verify.py --reference ../../pc1816-agent-kit/projective/control-game.json
"$python_bin" -B reconstruct.py
"$python_bin" -B controls/rigidity.py
"$python_bin" -B seven.py
"$python_bin" -B splits.py
"$python_bin" -B ../../pc1816-variable-state/verify_short.py
"$python_bin" -B bench/verify.py
"$python_bin" -B -m unittest test_support.TestExact
echo 'PASS Round 43 exact checks. Unrestricted 4x11, 5x8 and 6x7 remain open.'
