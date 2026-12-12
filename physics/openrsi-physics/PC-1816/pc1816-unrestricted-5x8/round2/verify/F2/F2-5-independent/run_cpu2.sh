#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 RAYON_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONWARNINGS=ignore
P=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
D=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data
H=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-independent
cd $H
$P iprice.py $D/mu_bcs02_200.json 0.21 $D/wcuts_exact_c1_float.json out/price_mu200_r021.json
$P iprice.py $D/piece_bcs0.2.json 0.2 $D/wcuts_exact_c1_float.json out/price_bcs02.json
$P iprice.py $D/piece_bc015.json 0.15 $D/wcuts_exact_c1_float.json out/price_bc015.json
