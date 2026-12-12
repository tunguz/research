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
../round43/controls/verify.py
../round44/loss.py
../round46/sparse/structure.py
../round47/heavy/keys.py
../round48/SHA256SUMS
../round48/verify_all.sh
CONSISTENT.md
README.md
alice/HUB.md
alice/PROOF.md
alice/extend.cpp
alice/hub.json.gz
alice/hub.py
alice/merge.cpp
alice/one.json.gz
alice/regular.py
alice/simple.py
alice/single.cpp
alice/ternary.json.gz
alice/trials.cpp
alice/two.json.gz
alice/verify.py
alice/whole.cpp
bob/PROOF.md
bob/graphs.txt.gz
bob/loss.jsonl.gz
bob/recover.py
bob/search.cpp
bob/verify.py
chain.py
consistent.py
control.py
discover.py
double/PROOF.md
double/double.py
double/loss.json.gz
double/pairs.cpp
four/PROOF.md
four/cover.cpp
four/graphs.py
four/loss.json.gz
four/verify.py
mixed/PROOF.md
mixed/advanced.py
mixed/cases.py
mixed/constraints.py
mixed/loss.jsonl.gz
mixed/marked.json.gz
mixed/proofs.py
mixed/search.cpp
mixed/shrink.py
mixed/verify.py
ordinary/PROOF.md
ordinary/augment.py
ordinary/loss.jsonl.gz
ordinary/options.cpp
ordinary/verify.py
test_solver.py
verify_alice.py
verify_all.sh
""".split())
seen=set()
for line in Path("SHA256SUMS").read_text().splitlines():
    digest,name=line.split("  ",1)
    if name not in expected or name in seen or sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit(f"unexpected, repeated or altered file {name}")
    seen.add(name)
if seen!=expected:
    raise SystemExit(f"missing digest entries {expected-seen}")
print("PASS",len(seen),"Round 49 digests")
PY
bash ../round48/verify_all.sh --checksums
if [[ "$#" -eq 1 && "$1" == "--checksums" ]]; then exit 0; fi
"$python_bin" -B control.py
"$python_bin" -B ../round46/sparse/structure.py
"$python_bin" -B four/verify.py --workers "$WORKERS"
"$python_bin" -B bob/verify.py --workers "$WORKERS" "$@"
"$python_bin" -B mixed/verify.py --workers "$WORKERS" "$@"
"$python_bin" -B verify_alice.py --workers "$WORKERS"
echo 'PASS Round 49 exact checks. The unrestricted minimum remains open.'
