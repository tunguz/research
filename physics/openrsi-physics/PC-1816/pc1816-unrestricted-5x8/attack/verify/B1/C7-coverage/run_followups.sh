#!/bin/zsh
# 1) positive controls (cores 23 and 19, certified in the archive) through the same instrumented harness
# 2) reproduction of the 20-relabelling run (fixed seed 7) with the current engine copy
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B1/C7-coverage
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
printf '%s\n' "23 0 9 10" "19 0 9 10" | \
  xargs -P 2 -L 1 zsh -c '$0 -B audit_lp_status.py $1 $2 $3 $4 audit/posctrl_core$1_d$2_D$3_pf$4.json > audit/posctrl_core$1_d$2_D$3_pf$4.log 2>&1' $PY
cd repro && $PY -B relabel_try.py /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax/results/cegar_P4B11_state.json 4 P4 --cores 16,21,22 --tries 20 --workers 2 > ../logs/repro_relabel_P4.log 2>&1
echo ALLDONE
