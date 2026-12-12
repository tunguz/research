#!/bin/bash
# Reproduce the five non-dead E57 bounds (thr 8, same settings as chain3.sh) and
# a positive control (Cabello orbit, known LP 9, run with thr 10: bound must be <= 9).
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
S=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors
echo "start rerun5 $(date)"
$PY $S/fast_lb.py jobs_rerun5.json --out rerun5.jsonl --thr 8.0 --usizes 150,243 --procs 1 > rerun5.log 2>&1
echo "start poscontrol $(date)"
$PY $S/fast_lb.py jobs_poscontrol_cabello.json --out poscontrol_cabello.jsonl --thr 10.0 --usizes 150,243 --procs 1 > poscontrol.log 2>&1
echo "done $(date)"
