#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python_bin="${PYTHON:-python3}"

"$python_bin" -B - <<'PY'
from hashlib import sha256
from pathlib import Path
rows = Path('SHA256SUMS').read_text().splitlines()
for row in rows:
    digest, path = row.split('  ', 1)
    if sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise SystemExit(f'Digest mismatch for {path}')
print(f'Verified {len(rows)} file digests.', flush=True)
PY
"$python_bin" -B ../round29/disks/local.py
"$python_bin" -B fifth/verify.py
"$python_bin" -B cover/verify.py
"$python_bin" -B axes/combined.py
"$python_bin" -B axes/trace.py
"$python_bin" -B ../round29/spectrum/verify.py
"$python_bin" -B ../round29/spectrum/interior.py
"$python_bin" -B - <<'PY'
from fractions import Fraction as F
def p(beta):
    return beta**2 / (1+beta**2)
# Every listed interval has just been replayed. Compare all joins in p.
ranges = [(F(0),F(33,5000)),(F(33,5000),F(2,125)),
          (p(F(127,1000)),p(F(7,40))),(p(F(7,40)),p(F(121,500))),
          (p(F(121,500)),p(F(99,400))),(F(9801,169801),p(F(3,5))),
          (F(1,4),F(1))]
end = F(0)
for lo,hi in ranges:
    if not (0 <= lo <= end <= hi <= 1):
        raise SystemExit(f'Invalid coverage join at {[lo,hi]}')
    end = hi
if end != 1:
    raise SystemExit('Incomplete tilt interval')
print('PASS all closed intervals join to 0 <= p <= 1 for the repeated eigenvalue 5/21.')
PY
