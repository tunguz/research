#!/bin/zsh
# phase 2 (CPU cap 2): negative/positive controls of my realizer; exploration around the realizable block 68;
# batch near-miss follow-up if time remains
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd ${0:A:h}
( $PY num_recheck.py exact_ctrl 8 num_exact_ctrl 1096.6331584 > num_exact_ctrl.log 2>&1 ; \
  $PY num_recheck.py pos_ctrl 32 num_pos_ctrl 1096.6331584 24 > num_pos_ctrl.log 2>&1 ; \
  timeout 240 $PY nearmiss_batch.py > nearmiss_batch.log 2>&1 ) &
( timeout 420 $PY explore68.py 330 > explore68.log 2>&1 ) &
wait
echo PHASE2 DONE
