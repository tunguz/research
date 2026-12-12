#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
D=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-stress
cd $D
echo "start $(date)"
$PY -B cont.py B8 43,131,100,83 12 res_cont.json
$PY -B control_dropedge.py res_control.json
./queue2.sh
echo "done4 $(date)"
