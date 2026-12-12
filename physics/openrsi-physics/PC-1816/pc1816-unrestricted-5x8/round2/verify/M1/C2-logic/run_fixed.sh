#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
T=../../../steered/exact5x8
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M1/C2-logic/
# negative control (should be UNSAT) and the same control without distinct rays
$PY -B fixed_graph_sat.py control_combinatorial_core.json 0 cover --L 3 --PM 2 --PJ 2
$PY -B fixed_graph_sat.py control_combinatorial_core.json 0 cover --distinct --L 3 --PM 2 --PJ 2 --E 2 --T 2
# baseline on the claimed 5-setting witnesses, then strong rules
for f in sat_witness_P5B3_d.json sat_witness_P5B8_d.json; do
  for i in 0 1; do
    for g in cover model; do
      $PY -B fixed_graph_sat.py $T/$f $i $g --distinct --L 3 --PM 2 --PJ 2
      timeout 600 $PY -B fixed_graph_sat.py $T/$f $i $g --distinct --L 4 --PM 3 --PJ 3 --E 3 --T 3
    done
  done
done
