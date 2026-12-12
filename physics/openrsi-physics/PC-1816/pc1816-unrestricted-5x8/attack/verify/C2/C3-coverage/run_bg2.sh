#!/bin/bash
# Lane A (1 proc): reproduce the lowest-valued earlier near-miss results (and a
# random sample) with the C2 fast_lb tool at thr 8.
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
S=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors
echo "start earlier spot $(date)"
$PY $S/fast_lb.py jobs_earlier_spot.json --out earlier_spot.jsonl --thr 8.0 --usizes 150,243 --procs 1 > earlier_spot.log 2>&1
echo "done earlier spot $(date)"
