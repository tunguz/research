#!/bin/sh
# usage: sh run_survey.sh PYTHON SCRATCH RAYDIR PROCS
PY=$1; SC=$2; RD=$3; NP=${4:-2}
export HF_LIB=$SC/libhfshoot.so
for K in 0.0001 0.001 0.005 0.01 0.02 0.03 0.037 0.0384 0.041 0.0425 0.0436 0.04381156477; do
  out=$SC/data/survey_K$K.pkl
  [ -f $out ] && continue
  $PY -B $SC/code/hf_survey.py $RD/rays_K${K}_c_f0.50.npz $K $out $NP
done
