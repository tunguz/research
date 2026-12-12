#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
V=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/N/N2-independent
$V run_lmin.py > lmin72.log 2>&1
$V scan_diag.py 30 > scan_diag.log 2>&1
$V robust_own.py u12 0,19,25,47,53 300 > robust_own_u12five.out 2>&1
