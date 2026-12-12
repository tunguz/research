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
../round44/loss.py
../round46/repeated/cycles.cpp
../round46/repeated/cycles_verify.py
../round47/copies/eight/cases.py
../round47/copies/eight/extend.py
../round47/copies/eight/one.txt
../round47/copies/eight/verify.py
../round47/copies/eight/whole.cpp
../round47/copies/enumerate.cpp
../round47/copies/verify.py
../round47/heavy/keys.py
../round48/bob/enlarge.py
../round49/SHA256SUMS
../round49/verify_all.sh
README.md
alice/PROOF.md
alice/classify.cpp
alice/loss.jsonl.gz
alice/one.cpp
alice/search.cpp
alice/verify.py
bob/PROOF.md
bob/canon.hpp
bob/complete.py
bob/extras.cpp
bob/graphs.txt.gz
bob/lift.cpp
bob/loss.jsonl.gz
bob/reduce.cpp
bob/search.cpp
bob/verify.py
discovery/README.md
discovery/fast.py
discovery/propose_fast.py
four/PROOF.md
four/enumerate.cpp
four/loss.json.gz
four/verify.py
mixed/PROOF.md
mixed/cases.py
mixed/check.cpp
mixed/core.cpp
mixed/extra.py
mixed/full.cpp
mixed/loss.jsonl.gz
mixed/norm.cpp
mixed/projections2.txt.gz
mixed/projections3.txt.gz
mixed/reduce.cpp
mixed/verify.py
mixedlight/PROOF.md
mixedlight/loss.jsonl.gz
mixedlight/verify.py
test_solver.py
twocopies.py
verify_all.sh
words.py
""".split())
seen=set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest,name=line.split("  ",1)
    if name not in expected or name in seen or sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit(f"unexpected, repeated or altered file {name}")
    seen.add(name)
if seen!=expected:
    raise SystemExit(f"missing digest entries {expected-seen}")
print("PASS",len(seen),"Round 50 digests")
PY
bash ../round49/verify_all.sh --checksums
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
"$python_bin" -B ../round49/control.py
"$python_bin" -B four/verify.py --workers "$WORKERS"
"$python_bin" -B alice/verify.py --workers "$WORKERS"
"$python_bin" -B mixedlight/verify.py --workers "$WORKERS" "$@"
"$python_bin" -B mixed/verify.py --workers "$WORKERS" "$@"
"$python_bin" -B bob/verify.py --workers "$WORKERS" "$@"
"$python_bin" -B words.py
echo 'PASS Round 50 exact checks. The unrestricted minimum remains open.'
