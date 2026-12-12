#!/bin/bash
# Re-run exact_tie_e2e.py over many seeds; one process at a time (CPU cap 2).
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
for seed in $(seq 1 60); do
  $PY -B exact_tie_e2e.py $seed > logs/seed_$seed.log 2>&1 || echo "seed $seed FAILED" >> logs/seed_failures.log
  cp results/exact_e2e.json results/exact_e2e_seed$seed.json
done
echo ALLDONE >> logs/seeds_done.log
