#!/bin/bash
# Phase chain after the E57 six-subset CG: u12 extensions (projective + CG),
# then CG on untested 5-basis configurations (5x8 step).  8 processes.
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
while pgrep -f "cg_batch.py results/jobs_e57_six.json" > /dev/null; do sleep 5; done
echo "start u12 ext $(date)"
$PY ext_six.py u12 --procs 8 > logs/ext6_u12.log 2>&1
$PY make_jobs.py results/ext6_u12.jsonl results/jobs_cg_ext6_u12.json
echo "start cg u12 ext $(date)"
$PY cg_batch.py results/jobs_cg_ext6_u12.json --out results/cg_ext6_u12.jsonl --procs 8 --stop-lb 7.0 --time-limit 600 > logs/cg_ext6_u12.log 2>&1
echo "start cg 5x8 $(date)"
$PY cg_batch.py results/jobs_5x8_cg.json --out results/cg_5x8.jsonl --procs 8 --stop-lb 8.0 --time-limit 600 > logs/cg_5x8.log 2>&1
echo "chain1 done $(date)"
