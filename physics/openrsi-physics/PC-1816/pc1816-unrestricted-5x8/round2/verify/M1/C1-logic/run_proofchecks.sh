#!/bin/zsh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
OUT=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M1/C1-logic
SRC=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
F=$OUT/files
date
for N in P4Ball_coinc_M1 P3Ball_coinc_M1; do
  echo "== drup_check (recompiled from source) $N"; $F/drup_check_mine $F/$N.cnf.gz $F/$N.drat.gz
done
for N in P3Ball_coinc_M1 P4Ball_coinc_M1; do
  echo "== indep_rup $N"; $PY $SRC/indep_rup.py $F/$N.cnf.gz $F/$N.drat.gz
done
date
