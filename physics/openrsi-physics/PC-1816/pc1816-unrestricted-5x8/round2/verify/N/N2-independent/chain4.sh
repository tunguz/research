#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
V=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/N/N2-independent
$V robust_own.py e57 0,10,11,16,21 150 > robust_own_e57b.out 2>&1
$V robust_own.py e57 0,10,11,12,16 150 > robust_own_e57c.out 2>&1
$V robust_own.py u12 0,19,21,43,53 120 > robust_own_u12b.out 2>&1
