#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent
for c in 43 100 131; do
  echo "free2 core $c start $(date)"
  $PY c8lm.py free2 $c 200 910000 1500 8 30000 results/free2_core$c.json
  echo "free2 core $c done $(date)"
done
