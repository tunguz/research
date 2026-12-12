#!/bin/sh
# rerun wpoints for classes certified with the first (bound-50) certificate SDP
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$(dirname "$0")"
for spec in "25 9 5 1 3" "0 0 0 0 1" "36 12 6 2 5" "30 12 6 1 2" "51 13 9 1 5"; do
  set -- $spec
  tag=$(printf "c%03d" $1)
  $PY -B wpoints.py $3 $4 $5 --tag $tag --want 8 > logs/wpoints_${tag}_rerun.out 2>&1
  tail -1 logs/wpoints_${tag}_rerun.out
done
