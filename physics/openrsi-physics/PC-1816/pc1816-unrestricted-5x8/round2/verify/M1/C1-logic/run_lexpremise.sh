#!/bin/zsh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
OUT=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M1/C1-logic
SRC=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd $OUT
date
echo "== lex_premise_m1 P3"; $PY -B $SRC/lex_premise_m1.py files/P3Ball_coinc_M1 files/state_P3B63.json --model coincident
echo "== lex_premise_m1 P4"; $PY -B $SRC/lex_premise_m1.py files/P4Ball_coinc_M1 files/state_P4B174.json --model coincident
date
