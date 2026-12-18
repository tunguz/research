#!/bin/sh
# Critical-value diagram: every pass in order.  FLOATING POINT throughout.
# Usage: sh run_all.sh PYTHON SCRATCH OUT RAYS CENSUS ODDCSV
#   SCRATCH  work folder outside the repository (code/, data/, logs/ are created; the two shooter libraries
#            librpshoot.so and libcxshoot.so must be built there first, see README section 9)
#   OUT      folder for the small results (this folder, if the results are to be replaced)
#   RAYS     ray data of the radial-phase study (its SCRATCH/data: rays_K*_c_f0.50/0.60.npz)
#   CENSUS   census data of the counterexample search (its SCRATCH: census/, census1440/, sector/)
#   ODDCSV   PROJECT/odd_maxima.csv
# At most 2 worker processes are used.  Times are wall-clock on a loaded 36-core machine.
set -e
PY=$1; S=$2; OUT=$3; RAYS=$4; CENSUS=$5; ODD=$6
export CX_LIB=$S/libcxshoot.so RP_SCRATCH=$S
cd $S
mkdir -p data/polar data/dbl logs
C=$S/code
# 1. PL critical points on the existing grids, then Newton (seconds to a minute)
$PY -B $C/cv_grid.py $RAYS $CENSUS data theta > logs/grid_theta.txt
$PY -B $C/cv_grid.py $RAYS $CENSUS data it > logs/grid_it.txt
for p in th50 th60 it it1440; do $PY -B $C/cv_refine.py data $p 2 > logs/refine_$p.txt; done
$PY -B $C/cv_sector.py $CENSUS data 2 > logs/sector.txt
# 2. new full-circle grids at extra levels (5 min)
for ph in th60 th50; do $PY -B $C/cv_polar.py data/polar $ph 1e-7,1e-6,1e-5,3e-5,3e-4,0.002,0.003,0.0075,0.039,0.0405,0.042 240 full 9 2; done > logs/polar_full.txt
$PY -B $C/cv_polar.py data/polar it 1e-7,1e-6,0.04381156477,0.04387921087,0.0438936107 240 full 9 2 >> logs/polar_full.txt
# 3. windows around the direction of A_dbl (3 min)
for ph in it th60 th50; do CV_PERDEC=8 $PY -B $C/cv_polar.py data/dbl $ph 1e-4,1e-3,0.005,0.01,0.02,0.03,0.038 241 dbl:0.05 10 2; done > logs/dbl.txt
# 4. tangency points at the tops, all three phases (10 s)
$PY -B $C/cv_tops.py $ODD data/tops.npy 0,1,2,3 > logs/tops_0123.txt
$PY -B $C/cv_tops.py $ODD data/tops2.npy 4,5,6,7,8,9,10,11 > logs/tops_4_11.txt
# 5. continuation of the branches away from the basin minimum (1 min)
CV_STEP=1.03 $PY -B $C/cv_follow.py data follow1.npy th50:0.0001:-22.796404485493:-4.600121680850 \
  th50:0.0001:-21.975963919084:-4.128134119104 it:0.0001:-22.774805989399:-4.593492464151 \
  it:0.0001:-21.620118727852:-3.829759668855 it:0.0001:-6.774641501396:0.421399905634 \
  it:0.0001:-7.566691422839:-0.018324604538 it:0.0001:-29.880675692478:-11.771754107566 > logs/follow1.txt
CV_STEP=1.02 $PY -B $C/cv_follow.py data follow2.npy it:0.0003:-18.378266730584:-3.022727350609 \
  th50:1e-05:-28.895718:-6.002133 it:0.0001:-29.880675692478:-11.771754107566 > logs/follow2.txt
# 6. seeds where Newton failed: smallest normalized gradient nearby, then Newton again (15 min)
$PY -B $C/cv_collect.py data $CENSUS data/gn_jobs.npy
$PY -B $C/cv_gnmin.py data/gn_jobs.npy data/gn_out.npy 0.5 2 > logs/gnmin.txt
# 7. A_dbl: the ray reversals of the radial-phase study (3 min) and the tongue (15 min)
$PY -B $C/cv_reversal.py data/reversal.txt > logs/reversal.txt
$PY -B $C/cv_angular.py it 0.01 3.556684738 4e-4 3.0 6.5 71 data/ang_it_0.01.txt 2
$PY -B $C/cv_angular.py th60 0.01 3.556684738 4e-4 3.0 6.5 71 data/ang_th60_0.01.txt 2
$PY -B $C/cv_angular.py it 0.0001 3.627828272 4e-4 3.0 6.5 71 data/ang_it_0.0001.txt 2
$PY -B $C/cv_angular.py it 0.03 3.469874291 4e-4 3.0 6.5 71 data/ang_it_0.03.txt 2
$PY -B $C/cv_zoom.py it 1e-4 -29.9409705144 -12.0114255280 2e-4 0.4 81 81 data/zoom_it_1e-4.npz > logs/zoom1.txt
$PY -B $C/cv_index.py data/zoom_it_1e-4.npz >> logs/zoom1.txt
$PY -B $C/cv_zoom.py it 0.01 -12.541383244805 -4.532209540745 4e-4 0.5 161 101 data/zoom_it_0.01_dbl.npz > logs/zoom_it_0.01.txt
$PY -B $C/cv_index.py data/zoom_it_0.01_dbl.npz >> logs/zoom_it_0.01.txt
$PY -B $C/cv_zoom.py it 1e-4 -29.880675692478 -11.771754107566 0.03 0.6 121 81 data/zoom_it_sliver.npz > logs/zoom_sliver.txt
$PY -B $C/cv_index.py data/zoom_it_sliver.npz >> logs/zoom_sliver.txt
$PY -B $C/cv_toptable.py data > $OUT/tops_table.txt
# 8. box counts, table and figure (1 min)
$PY -W ignore -B $C/cv_cost.py $RAYS 0.60 4 1e-3 > data/cost_f0.60.txt
$PY -W ignore -B $C/cv_cost.py $RAYS 0.50 4 1e-3 > data/cost_f0.50.txt
$PY -W ignore -B $C/cv_diagram.py data $OUT
cp data/reversal.txt data/ang_*.txt data/cost_f0.60.txt data/cost_f0.50.txt $OUT/
mkdir -p $OUT/logs && cp logs/*.txt $OUT/logs/
