#!/bin/bash
# C8 verification: plain (non-conservative) column generation to convergence
# for the configurations cited in claim C8 (sequential, one process).
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
for spec in "real2 0,2,8,11,18,20" "real2 0,1,8,10,15,17" "real2 1,5,14,16,20,21" "real2 0,8,22,23,24,25" "real2 1,2,5,8,10,22" "real2 0,2,8,10,15,17" "real2 0,8,10,15,17,18" "real2 0,1,8,11,18,20"; do
  set -- $spec
  tag=$1_$(echo $2 | tr , -)
  $PY run_cg.py $1 $2 out/${tag}_plain.json --tlim 600 > logs/${tag}_plain.log 2>&1
  tail -1 logs/${tag}_plain.log
done
echo "ties done $(date)"
