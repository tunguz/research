#!/bin/sh
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M1/C6-independent
for g in perp pole trans eigen chain; do
  $PY ablate.py $g maplechrono 240 ablation/abl11_${g}_maplechrono.json --B 11
done
