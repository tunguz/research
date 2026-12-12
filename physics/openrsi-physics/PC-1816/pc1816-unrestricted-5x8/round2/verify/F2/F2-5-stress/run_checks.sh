#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
T=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data
C=$T/wcuts_exact_c1_float.json
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-stress
$PY check_mu.py ball010_region $T/region_ball0.1.json 0.1 none 1.1 > logs/check_ball010_region.log 2>&1
$PY check_mu.py ball010_piece $T/piece_ball010.json 0.1 none 1.0588235294117647 > logs/check_ball010_piece.log 2>&1
$PY check_mu.py bc015 $T/piece_bc015.json 0.15 $C 1.1428571428571432 > logs/check_bc015.log 2>&1
$PY check_mu.py bcs02 $T/piece_bcs0.2.json 0.2 $C 1.0683333333333334 > logs/check_bcs02.log 2>&1
$PY check_mu.py mu200_r021 $T/mu_bcs02_200.json 0.21 $C 1.18 > logs/check_mu200_r021.log 2>&1
$PY check_mu.py mu200_r020 $T/mu_bcs02_200.json 0.2 $C > logs/check_mu200_r020.log 2>&1
$PY check_mu.py whole_s2 $T/ckpt_whole_s2.json none $C 1.378197157478925 > logs/check_whole_s2.log 2>&1
echo done > logs/run_checks.done
