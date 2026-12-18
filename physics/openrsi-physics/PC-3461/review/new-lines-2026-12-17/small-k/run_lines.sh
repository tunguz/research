#!/bin/sh
# Parallel-line corner censuses (sk_lines.py); arguments: python SCRATCH
PY=$1; S=$2
for K in 1e-06 1e-09 1e-12; do
  $PY -B $S/code/sk_lines.py $S/lines $K V1 -4,5,181 2 0.4,1.0,61
  $PY -B $S/code/sk_lines.py $S/lines $K V2 -5,5,121 2
  $PY -B $S/code/sk_lines.py $S/lines $K V3 -5,5,121 2
done
