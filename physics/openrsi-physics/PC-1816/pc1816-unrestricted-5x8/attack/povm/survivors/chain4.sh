#!/bin/bash
# Lane 4 (2 processes), replacing the tail of chain2.sh (which stopped with a
# shell syntax error after its real2 stage because the script file was edited
# while running): gauss2 sixth-basis extensions (threshold 7), then the 5x8
# lower bounds in REVERSE job order into a separate file (merged with
# results/fast_5x8.jsonl by summarize_c2.py).
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
echo "start fast gauss2 ext $(date)"
$PY fast_lb.py results/jobs_cg_ext6_gauss2.json --out results/fast_ext6_gauss2.jsonl --thr 7.0 --procs 2 > logs/fast_ext6_gauss2.log 2>&1
$PY -c "import json; J=json.load(open('results/jobs_5x8_cg.json')); json.dump(J[::-1], open('results/jobs_5x8_cg_rev.json','w'))"
echo "start fast 5x8 reverse $(date)"
$PY fast_lb.py results/jobs_5x8_cg_rev.json --out results/fast_5x8_rev.jsonl --thr 8.0 --usizes 150,243 --procs 2 --skip results/fast_5x8.jsonl > logs/fast_5x8_rev.log 2>&1
echo "chain4 done $(date)"
