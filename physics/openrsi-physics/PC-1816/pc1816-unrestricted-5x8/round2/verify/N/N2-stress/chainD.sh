#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/N/N2-stress
$PY rcg_dump.py u12 0,19,21,25,47,53 400 --nomulti --nolincuts > rcg_dump_u12e.log 2>&1
$PY reprice_dump.py dump_u12_0-19-21-25-47-53_wordcuts.jsonl 1e-6 > reprice_u12e.log 2>&1
