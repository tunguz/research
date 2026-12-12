#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
T=../../../steered/exact5x8
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M1/C2-logic/
for f in sat_witness_P6B7_d.json sat_witness_P7B6_d.json; do
  for g in cover model; do
    timeout 900 $PY -B fixed_graph_sat.py $T/$f 0 $g --distinct --L 3 --PM 2 --PJ 2 --E 2 --T 2
  done
done
