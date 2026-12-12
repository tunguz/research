#!/bin/bash
# Reproduce two records of results/completion_e57_six.jsonl with the track's own
# script (1 process, single-threaded BLAS).  Output only in this folder.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
SURV=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors
OUT=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/C2/C4-coverage
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd $SURV
$PY run_completion.py $OUT/jobs_repro.json --out $OUT/repro_completion.jsonl --k 6 --ncov 8 --procs 1
