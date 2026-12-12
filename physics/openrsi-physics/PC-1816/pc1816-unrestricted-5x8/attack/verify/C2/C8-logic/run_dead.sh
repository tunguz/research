#!/bin/bash
# C8 verification: dead-word certificates (dead_cert.py) for the cited configurations, one lane.
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
for spec in "$@"; do
  set -- $spec
  $PY dead_cert.py $1 $2 > logs/dead_cert_$1_$(echo $2 | tr , -).log 2>&1
  tail -1 logs/dead_cert_$1_$(echo $2 | tr , -).log
done
