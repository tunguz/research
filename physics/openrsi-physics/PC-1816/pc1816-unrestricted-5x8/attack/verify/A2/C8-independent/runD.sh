#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent
for c in 43 100 131; do
  echo "trf core $c start $(date)"
  $PY c8trf.py $c 120 970000 1500 6 20000 0.5 results/trf_core$c.json
done
echo "all done $(date)"
