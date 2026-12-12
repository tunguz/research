#!/bin/bash
# Full-convergence reruns (fractional POVM cover to convergence) for the
# configurations with the smallest early-stopped bounds in each family.
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
run() { $PY cg_full.py $1 $2 results/full/$1_$(echo $2 | tr , -).json > logs/full_$1_$(echo $2 | tr , -).log 2>&1; }
if [ "$1" = "A" ]; then
  run u12 1,3,7,19,45,57
  run real2 1,2,4,7,8,24
  run gauss2 0,3,9,15,17,30
  run u12 1,2,7,9,23,45
else
  run u12 1,3,7,19,45,61
  run real2 1,5,8,11,19,21
  run gauss2 0,3,9,15,17,55
  run e57 0,1,10,12,14,16
fi
echo "queue $1 done $(date)"
