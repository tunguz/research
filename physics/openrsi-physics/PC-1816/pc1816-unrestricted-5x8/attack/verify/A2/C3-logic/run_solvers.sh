#!/bin/bash
# sequential cross-solver runs on the archived formula (one process at a time)
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C3-logic
for S in kissat404 lingeling maplechrono cadical153; do
  $PY -B check_formula.py --solver $S --out res_archived_$S.json > log_archived_$S.txt 2>&1
done
echo done > solvers_done.flag
