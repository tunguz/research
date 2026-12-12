#!/bin/zsh
# runs the 6 audit jobs, at most 2 at a time
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B1/C7-coverage
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
printf '%s\n' "16 0 9 12" "21 0 9 12" "22 0 9 12" "16 1 9 10" "21 1 9 10" "22 1 9 10" | \
  xargs -P 2 -L 1 zsh -c '$0 -B audit_lp_status.py $1 $2 $3 $4 audit/core$1_d$2_D$3_pf$4.json > audit/core$1_d$2_D$3_pf$4.log 2>&1' $PY
echo ALLDONE
