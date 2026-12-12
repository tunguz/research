#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent
echo "fixed core 100 start $(date)"
$PY c8lm.py fixed 100 0.966383 0.023076923076923078,0.03076923076923077,0.038461538461538464,0.046153846153846156 60 920000 4000 results/fixed_core100_s2_0.966383.json
echo "fixed core 100 done $(date)"
for c in 43 100 131; do
  echo "homotopy core $c start $(date)"
  $PY c8lm.py homotopy $c 16 930000 0.4 8 3000 results/homotopy_core$c.json
  echo "homotopy core $c done $(date)"
done
