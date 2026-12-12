#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
SRC=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/E2/C2-logic/track_copy
for f in anystate_certs anystate_certs2 anystate_certs3 anystate_certs4 anystate_certs5 anystate_certs6 anystate_certs7; do
  echo "== $f $(date +%T)"
  /usr/bin/time -p $PY -B verify_anystate.py $SRC/results/$f.jsonl
done
echo "== done $(date +%T)"
