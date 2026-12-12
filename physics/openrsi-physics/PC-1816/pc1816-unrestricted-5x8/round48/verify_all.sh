#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
export WORKERS="${WORKERS:-12}"
if [[ "$#" -gt 1 || ( "$#" -eq 1 && "$1" != "--quick" && "$1" != "--checksums" ) ]]; then
    echo 'usage: verify_all.sh [--quick|--checksums]' >&2
    exit 2
fi
"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path

expected=set("""
README.md frontier.py reference.py test_solver.py verify_all.sh
alice/PROOF.md alice/one.py alice/many.py alice/cover.cpp
alice/one.json.gz alice/many.json.gz alice/verify.py
analytic/PROOF.md analytic/verify.py analytic/TWO.md analytic/two.py
bob/PROOF.md bob/canon.hpp bob/enlarge.py bob/extras.cpp bob/graphs.txt.gz
bob/hub.cpp bob/lift.cpp bob/lift.hpp bob/loss.jsonl.gz bob/low.py bob/reduce.cpp
bob/verify.py
onebob/PROOF.md onebob/verify.py onebob/loss.json.gz
special/PROOF.md special/loss.json.gz special/propose.py
special/search.cpp special/small.cpp special/verify.py
../round47/verify_all.sh ../round47/SHA256SUMS
""".split())
seen=set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest,name=line.split("  ",1)
    if name not in expected or name in seen or sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit(f"unexpected, repeated or altered file {name}")
    seen.add(name)
if seen!=expected:
    raise SystemExit(f"missing digest entries {expected-seen}")
print("PASS",len(seen),"Round 48 digests")
PY
bash ../round47/verify_all.sh --checksums
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
"$python_bin" -B reference.py
"$python_bin" -B ../round46/sparse/structure.py
"$python_bin" -B ../round47/copies/five/verify.py
"$python_bin" -B ../round47/heavy/verify.py --workers "$WORKERS"
"$python_bin" -B analytic/verify.py
"$python_bin" -B analytic/two.py
"$python_bin" -B special/verify.py
"$python_bin" -B onebob/verify.py --workers "$WORKERS"
"$python_bin" -B alice/verify.py --workers "$WORKERS"
"$python_bin" -B bob/verify.py --workers "$WORKERS" "$@"
echo 'PASS Round 48 exact checks. The unrestricted minimum remains open.'
