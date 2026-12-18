#!/bin/sh
# Tongue scans for triple crossings (sk_tongue.py). Arguments: python SCRATCH
PY=$1; S=$2
$PY -B $S/code/sk_tongue.py $S/tongue_K0.001.txt 0.001 2.78,2.85,351 2
$PY -B $S/code/sk_tongue.py $S/tongue_K1e-09.txt 1e-9 2.66,2.74,401 2
