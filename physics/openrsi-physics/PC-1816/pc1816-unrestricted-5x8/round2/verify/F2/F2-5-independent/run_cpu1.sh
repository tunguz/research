#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 RAYON_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONWARNINGS=ignore
P=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
D=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data
H=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-independent
cd $H
$P iprice.py $D/region_ball0.08.json 0.08 none out/price_ball008.json
$P iprice.py $D/piece_ball010.json 0.1 none out/price_piece_ball010.json
$P iprice.py $D/region_ball0.1.json 0.1 none out/price_region_ball010.json
