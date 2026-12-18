#!/bin/sh
# More corner line censuses at larger K, then a dense sector census at A_dbl at K = 1e-9. Arguments: python SCRATCH
PY=$1; S=$2
for K in 1e-03 1e-04; do
  $PY -B $S/code/sk_lines.py $S/lines $K V1 -4,5,181 2 0.4,1.0,61
  $PY -B $S/code/sk_lines.py $S/lines $K V2 -5,5,121 2
  $PY -B $S/code/sk_lines.py $S/lines $K V3 -5,5,121 2
done
# sector around the direction of A_dbl from c(K) at K = 1e-9 (2.702 rad) and 1e-12 (2.695 rad), +-0.16 rad
CX_SUBDIR=sector CX_UMAX=13 CX_DIMAX=0.1 CX_REFINE=8 CX_THETA=2.542,2.862 $PY -B $S/code/cx_census.py $S/run 1e-9 600 2
CX_SUBDIR=sector CX_UMAX=13 CX_DIMAX=0.1 CX_REFINE=8 CX_THETA=2.535,2.855 $PY -B $S/code/cx_census.py $S/run 1e-12 600 2
