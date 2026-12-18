#!/bin/sh
# Radial-phase study, all passes (3 worker processes at a time). FLOATING POINT.
# usage: sh run_all.sh PYTHON SCRATCH OUT
#   SCRATCH must contain code/ (copies of the scripts of this folder) and librpshoot.so, built by
#     clang++ -O3 -std=c++20 -shared -fPIC rp_shoot.cpp -o SCRATCH/librpshoot.so
#   rp_rays.py skips levels whose output file already exists.
PY=$1; SCR=$2; OUT=$3
KS="0.0001 0.001 0.005 0.01 0.015 0.02 0.025 0.03 0.034 0.037 0.0384 0.0384857 0.0395 0.041 0.0425 0.0433 0.0436 0.04375647983 0.043811564766 0.043879210867 0.043893610699"
# 1. rays from c(K), f = 1/2: 360 uniform rays + 60 rays clustered on the direction of A_dbl
for K in $KS; do $PY -B $SCR/code/rp_rays.py $SCR $K 360 60 c 0.5 3; done
# 2. the part of the region outside UNIFORM_SHOT's domain (A_dbl direction, small K)
$PY -B $SCR/code/rp_hole.py $SCR $OUT 3
# 3. the centre on a fine K grid
$PY -B $SCR/code/rp_centre.py $SCR $OUT 0.5 3
# 4. rays from the minimiser c*(K) of Theta, f = 1/2
for K in $KS; do $PY -B $SCR/code/rp_rays.py $SCR $K 120 30 cstar 0.5 3; done
# 5. rays from c(K) with the mid-section fraction f = 0.6
for K in $KS; do $PY -B $SCR/code/rp_rays.py $SCR $K 180 40 c 0.6 3; done
# 6. deep-end asymptotics, adaptive re-sampling of unresolved rays, box counts
$PY -B $SCR/code/rp_ends.py $SCR $OUT 0.5 3
$PY -B $SCR/code/rp_dbl.py $SCR $OUT 0.5 3
$PY -B $SCR/code/rp_cost.py $SCR $OUT
# 7. tables and figure
$PY -B $SCR/code/rp_analyze.py $SCR $OUT 0.5
$PY -B $SCR/code/rp_analyze.py $SCR $OUT 0.6
$PY -B $SCR/code/rp_figure.py $SCR $OUT
echo ALLDONE
