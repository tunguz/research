#!/bin/bash
# Follow-up queue (2 workers): core 43 along the triangle edge vs the corner vs its 2m-edge minimiser,
# and core 83 on the 2m edge with free s2 at larger budget.
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
D=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-stress
cd $D
echo "start $(date)"
$PY -B edgefam.py B8 43 fixed 0.9581028356524274,0.04189716435577807 32 15000 2 res_c43.json
$PY -B edgefam.py B8 43 fixed 0.9615384615384616,0.038461538461538464 32 15000 2 res_c43.json
$PY -B edgefam.py B8 43 fixed 0.9988358,0.038461538461538464 32 15000 2 res_c43.json
echo "done $(date)"
