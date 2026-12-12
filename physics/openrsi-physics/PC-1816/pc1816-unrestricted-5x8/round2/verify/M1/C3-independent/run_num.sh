#!/bin/zsh
# two shards (CPU cap 2): provisional cores, then controls
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd ${0:A:h}
( SHARD=0/2 $PY num_recheck.py prov_active 32 num_prov_shard0 > num_prov_shard0.log 2>&1 ; \
  $PY num_recheck.py pos_ctrl 32 num_pos_ctrl 1096.6331584 24 > num_pos_ctrl.log 2>&1 ) &
( SHARD=1/2 $PY num_recheck.py prov_active 32 num_prov_shard1 > num_prov_shard1.log 2>&1 ; \
  $PY num_recheck.py exact_ctrl 16 num_exact_ctrl > num_exact_ctrl.log 2>&1 ) &
wait
