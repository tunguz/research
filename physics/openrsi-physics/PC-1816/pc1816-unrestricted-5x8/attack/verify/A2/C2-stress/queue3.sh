#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
D=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-stress
cd $D
# wait for the first queue to finish (no more than 2 worker processes at any time)
until grep -q "^done" queue.log; do sleep 2; done
echo "start $(date)"
$PY -B cont.py B8 43,131,100,83 12 res_cont.json
$PY -B cont.py P4B11 1,3 12 res_cont.json
$PY -B control_dropedge.py res_control.json
./queue2.sh
echo "done3 $(date)"
