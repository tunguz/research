#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 RAYON_NUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
T=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data
C=$T/wcuts_exact_c1_float.json
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-stress
$PY controls.py > logs/controls.log 2>&1
$PY check_mu.py mu200_r020 $T/mu_bcs02_200.json 0.2 $C > logs/check_mu200_r020.log 2>&1
$PY check_mu.py bcs02_orig_r021 $T/piece_bcs0.2.json 0.21 $C > logs/check_bcs02_orig_r021.log 2>&1
echo done > logs/run_checks2.done
