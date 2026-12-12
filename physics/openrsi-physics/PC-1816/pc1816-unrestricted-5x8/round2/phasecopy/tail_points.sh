#!/bin/sh
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$(dirname "$0")"
# classes from the end of the batch order: class seed a b
for spec in "1 0 0 2" "160 24 1 2" "154 23 1 5" "152 23 1 3"; do
  set -- $spec
  tag=$(printf "c%03d" $1)
  [ -f certs/pointsG_$tag.json ] && continue
  $PY -B wpoints.py $2 $3 $4 --tag $tag --want 8 > logs/wpoints_${tag}.log 2>&1
  tail -1 logs/wpoints_${tag}.log
done
