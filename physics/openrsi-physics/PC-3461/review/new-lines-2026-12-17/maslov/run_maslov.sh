#!/bin/sh
# Replay of the Maslov study (FLOATING POINT). About 1 h on 2 processes of a loaded 36-core machine.
#
# Usage: sh run_maslov.sh CENSUS_ROOT WORK [PROCS]
#   CENSUS_ROOT  folder holding census/ and sector/ of the counterexample search (its cx_census.py output)
#   WORK         empty scratch folder outside the repository; everything is written there
# Needs PY (python with numpy, scipy, matplotlib) and clang++; optional PROF = census profile pickle.
set -e
R=$1; W=$2; P=${3:-2}
HERE=$(cd "$(dirname "$0")" && pwd)
PY=${PY:-python3}
mkdir -p "$W/data" "$W/data_sector"
clang++ -O3 -std=c++20 -shared -fPIC "$HERE/ms_shoot.cpp" -o "$W/libmsshoot.so"
export MS_LIB="$W/libmsshoot.so"
cd "$W"
$PY -B "$HERE/ms_validate.py" > validate.txt
# 1. refined crossings with local differences on every census level, orders 0-10 (skips absent orders)
for f in "$R"/census/K*.npz; do
  K=$(basename "$f" .npz | sed 's/^K//')
  $PY -B "$HERE/ms_surface.py" "$R/census" data "$K" 0,1,2,3,4,5,6,7,8,9,10 1 "$P"
done
# 2. dense hairpin sectors (no differences), for the reversal-free check
for K in 1e-05 0.0001 0.001 0.004 0.01 0.02 0.03 0.038; do
  MS_MINFRAC=0 $PY -B "$HERE/ms_surface.py" "$R/sector" data_sector "$K" 0,1,2,3,4,5,6,7,8,9,10 0 "$P"
done
# 3. analyses
$PY -B "$HERE/ms_analyze2.py" data > maslov_table.txt
$PY -B "$HERE/ms_merge.py" data data_sector > merge_check.txt
$PY -B "$HERE/ms_maslov4d.py" data 0.01:0 0.02:0 0.0245:0 0.01:1 0.02:1 0.035:1 0.038:1 0.02:2 0.035:2 0.038:2 \
    0.041:2 0.035:3 0.041:3 0.0425:3 0.041:4 0.043:4 0.043:5 > maslov4d_check.txt
$PY -B "$HERE/ms_acid.py" data acid_points.txt 30 1e-3 1e-3 "$P" > acid_summary.txt
$PY -B "$HERE/ms_folds.py" data 0 1 2 3 4 5 6 7 8 9 10 > folds_kappaV.txt
$PY -B "$HERE/ms_E_D.py" data 0 1 2 3 4 5 6 7 8 9 10 > E_D_tests.txt
specs=""
for n in 1 2 3 4; do for K in 0.0001 0.001 0.004 0.01 0.02; do specs="$specs $K:$n:3"; done; done
$PY -B "$HERE/ms_E_verify.py" data E_verify.txt 16 "$P" $specs > /dev/null
specs=""
for n in 5 6 7 8 9 10; do for K in 0.0001 0.001 0.01 0.02; do specs="$specs $K:$n:1"; done; done
$PY -B "$HERE/ms_E_verify.py" data E_verify_far.txt 16 "$P" $specs > /dev/null
$PY -B "$HERE/ms_E_pairs.py" data 0.0001:1:54:199 0.02:1:17:176 0.001:2:104:251 0.001:3:132:274 0.02:4:67:224 \
    0.02:5:96:247 0.02:6:111:263 > E_pairs.txt
$PY -B "$HERE/ms_chart.py" data 1 3 5 7 9 > chart_search_odd.txt
$PY -B "$HERE/ms_figure.py" data data_sector figure_maslov.png
# optional: conventions against the independently joined census profiles (pickle of the order-four review)
if [ -n "$PROF" ]; then $PY -B "$HERE/ms_prof_check.py" "$PROF" 40 1 > prof_check.txt; fi
