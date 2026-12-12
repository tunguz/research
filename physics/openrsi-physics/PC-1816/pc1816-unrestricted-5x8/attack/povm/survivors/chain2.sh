#!/bin/bash
# Second lane (2 processes): fractional POVM cover (CG seeded with exact
# special-line masks + singletons, stop once the Farley bound LB > 7) on the
# sixth-basis extensions of the best real2 / gauss2 near-misses (parents =
# 5-configurations with the smallest fractional POVM covers).  The extension
# lists were produced by ext_six.py --parents (first version of this lane).
# A first attempt with conservative seeding (all free triples) gave valid but
# much weaker bounds (about 7.06-8 instead of 13) and was abandoned; its
# 5 records are kept in results/cg_ext6_real2_conservative_seed.jsonl.
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python

echo "start cg real2 ext $(date)"
$PY cg_batch.py results/jobs_cg_ext6_real2.json --out results/cg_ext6_real2.jsonl --procs 2 --stop-lb 7.0 --time-limit 400 > logs/cg_ext6_real2.log 2>&1
echo "start cg gauss2 ext $(date)"
$PY cg_batch.py results/jobs_cg_ext6_gauss2.json --out results/cg_ext6_gauss2.jsonl --procs 2 --stop-lb 7.0 --time-limit 400 > logs/cg_ext6_gauss2.log 2>&1
echo "chain2 done $(date)"
