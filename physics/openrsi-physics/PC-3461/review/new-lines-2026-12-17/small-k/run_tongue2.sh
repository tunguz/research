#!/bin/sh
# Tongue scans at moderate K (sk_tongue.py). Arguments: python SCRATCH
PY=$1; S=$2
$PY -B $S/code/sk_tongue.py $S/tongue_K0.01.txt 0.01 2.96,3.02,601 2
$PY -B $S/code/sk_tongue.py $S/tongue_K0.03.txt 0.03 3.25,3.31,601 2
# fine scan at K = 1e-3 (step 2e-5 rad), about 15 min
$PY -B $S/code/sk_tongue.py $S/tongue_K0.001_fine.txt 0.001 2.795,2.830,1751 2
