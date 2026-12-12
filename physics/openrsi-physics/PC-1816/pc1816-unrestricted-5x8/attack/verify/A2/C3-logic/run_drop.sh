#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C3-logic
for D in 27 1; do
  $PY -B indep_model.py --solver cadical195 --cores cores_minus_$D.json --out res_indep_minus_$D.json > log_indep_minus_$D.txt 2>&1
done
echo done > drop_done.flag
