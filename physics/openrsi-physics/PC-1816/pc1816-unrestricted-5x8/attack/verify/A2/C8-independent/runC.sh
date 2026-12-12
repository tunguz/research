#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent
echo "edge core 43 start $(date)"
$PY c8lm.py edge 43 0.995,0.99865,0.9995 30 940000 3000 4 20000 results/edge_core43.json
echo "edge core 100 start $(date)"
$PY c8lm.py edge 100 0.961539,0.966383,0.97,0.975 30 950000 3000 4 20000 results/edge_core100.json
echo "edge core 131 start $(date)"
$PY c8lm.py edge 131 0.961539,0.963,0.966 30 960000 3000 4 20000 results/edge_core131.json
echo "all done $(date)"
