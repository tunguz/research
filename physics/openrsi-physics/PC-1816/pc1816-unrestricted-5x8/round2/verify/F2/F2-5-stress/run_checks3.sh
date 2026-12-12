#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 RAYON_NUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
T=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data
C=$T/wcuts_exact_c1_float.json
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-stress
until [ -f logs/run_checks2.done ]; do sleep 2; done
$PY control_cabello.py > logs/control_cabello.log 2>&1
$PY check_near.py bcs02 $T/piece_bcs0.2.json 0.2 $C 1.0683333333333334 > logs/near_bcs02.log 2>&1
$PY check_near.py ball008 $T/region_ball0.08.json 0.08 none 1.0 > logs/near_ball008.log 2>&1
echo done > logs/run_checks3.done
