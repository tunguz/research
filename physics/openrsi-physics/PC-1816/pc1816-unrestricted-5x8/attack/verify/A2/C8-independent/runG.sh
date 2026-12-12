#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent
while pgrep -f "runF.sh" > /dev/null; do sleep 3; done
echo "savebest core 100 s3=0.5/26 start $(date)"
$PY savebest.py 100 0.966383 0.019230769230769232 980000 40 4000 results/best_point_core100_s3_0.5over26.json
echo "all done $(date)"
