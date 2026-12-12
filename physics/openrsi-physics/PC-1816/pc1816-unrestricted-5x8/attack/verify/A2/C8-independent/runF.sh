#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent
while pgrep -f "runE.sh" > /dev/null; do sleep 3; done
echo "savebest core 100 start $(date)"
$PY savebest.py 100 0.966383 0.038461538461538464 920000 60 4000 results/best_point_core100_edge.json
echo "all done $(date)"
