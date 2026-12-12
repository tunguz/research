#!/bin/zsh
# Continuous offline certification of provisional cores (1 process): refresh a snapshot of the loop
# state, try B1's engine on not-yet-tried provisional cores (most-hit first), repeat until DEADLINE.
HERE=${0:A:h}
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
DEADLINE=$1
cd $HERE
while [[ $(date +%s) -lt $DEADLINE ]]; do
  cp state_ladder.json logs/state_5x8_snapshot_for_certify.json
  $PY certify_prov.py logs/state_5x8_snapshot_for_certify.json --max 8 --budget 90 --minutes 12
  sleep 5
done
