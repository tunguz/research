#!/bin/bash
# Sequential queue, 2 worker processes at a time (CPU cap 2).
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
D=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-stress
cd $D
echo "start $(date)"
# 1. core 83 at its reported triangle-edge point and at the triangle/2m corner P10 (fixed states)
$PY -B edgefam.py B8 83 fixed 0.9610912332295594,0.038908766772933825 32 8000 2 res_fixed.json
$PY -B edgefam.py B8 83 fixed 0.9615384615384616,0.038461538461538464 32 8000 2 res_fixed.json
# 2. triangle edge with free s3 in [1/26, 0.12] and 2m edge with free s2, for cores with triangle-edge endpoints
$PY -B edgefam.py B8 83,43,100,131,127 tri 0.12 24 8000 2 res_tri.json
$PY -B edgefam.py B8 83,43,100,131,127 twom 0 24 8000 2 res_twom.json
# 3. re-profile the non-monotone triangle-line points of profile_B8.json (cores 43, 86)
for s3 in 0.0333333333333333 0.0384615384615385 0.05; do
  s2=$(python3 -c "print(1-$s3)")
  $PY -B edgefam.py B8 43,86 fixed $s2,$s3 32 6000 2 res_reprofile.json
done
echo "done $(date)"
