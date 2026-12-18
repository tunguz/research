#!/bin/sh
# Re-run of the original Experiment 1 pipeline (scratch copies) on the hand-over grid.
# Usage: sh run_exp1rule.sh PYTHON SCRATCHDIR
PY=$1; D=$2
export EXP1_KS=0.030,0.031,0.032,0.033,0.034,0.0345,0.035,0.0355,0.036,0.0365,0.037,0.0375,0.038,0.0385,0.039,0.0395,0.040,0.0405,0.041,0.0415,0.042,0.0425,0.043,0.0433,0.0436
export EXP1_NOGRAD=1 EXP1_NMAX=30
timeout 5400 $PY -B exp1_depth.py $D 2 && timeout 3600 $PY -B exp1_levels.py $D 2 && \
EXP1_DECISION=$D/dec_tube05.txt EXP1_TABLES=$D/tables_tube05.txt EXP1_FIGURE=$D/fig_tube05.png timeout 1800 $PY -B exp1_analysis.py $D > $D/an05.log 2>&1 ; \
EXP1_TUBE=0.8 EXP1_DECISION=$D/dec_tube08.txt EXP1_TABLES=$D/tables_tube08.txt EXP1_FIGURE=$D/fig_tube08.png timeout 1800 $PY -B exp1_analysis.py $D > $D/an08.log 2>&1
echo done
