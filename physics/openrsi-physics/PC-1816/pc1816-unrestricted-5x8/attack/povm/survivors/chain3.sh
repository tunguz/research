#!/bin/bash
# Lane 3 (5 processes), replacing the slow full-CG u12 lane (chain1b.sh,
# stopped after 76 of 404 configurations): subset-first lower bounds for the
# remaining u12 sixth-basis extensions (threshold 7), then for the untested
# 5-basis configurations (5x8 step, threshold 8).
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
echo "start fast u12 ext $(date)"
$PY fast_lb.py results/jobs_cg_ext6_u12.json --out results/fast_ext6_u12.jsonl --thr 7.0 --procs 5 --skip results/cg_ext6_u12.jsonl > logs/fast_ext6_u12.log 2>&1
echo "start fast 5x8 $(date)"
$PY fast_lb.py results/jobs_5x8_cg.json --out results/fast_5x8.jsonl --thr 8.0 --usizes 150,243 --procs 5 > logs/fast_5x8.log 2>&1
echo "chain3 done $(date)"
