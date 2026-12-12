#!/bin/bash
# usage: run_list.sh SOLVER lib:idx lib:idx ...
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
SOLVER=$1; shift
for spec in "$@"; do
  lib=${spec%%:*}; idx=${spec#*:}
  tag=${lib}_$(echo $idx | tr ',' '-')_${SOLVER}
  $PY indep_cover.py $lib $idx res_${tag}.json --solver $SOLVER --time 900 > out_${tag}.txt 2>&1
  tail -1 out_${tag}.txt
done
