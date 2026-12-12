#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
V=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/N/N2-independent
while pgrep -f chain2.sh > /dev/null; do sleep 2; done
$V robust_own.py real2 0,22,23,24,25 420 > robust_own_real2five.out 2>&1
