#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent
while pgrep -f "runC.sh" > /dev/null; do sleep 3; done
echo "fixed core 100 small s3 start $(date)"
$PY c8lm.py fixed 100 0.966383 0.019230769230769232,0.015384615384615385 40 980000 4000 results/fixed_core100_small_s3.json
echo "fixed core 131 start $(date)"
$PY c8lm.py fixed 131 0.961539 0.023076923076923078,0.038461538461538464 40 990000 4000 results/fixed_core131.json
echo "all done $(date)"
