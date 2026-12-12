#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/N/N2-stress
$PY reprice_dump.py dump_e57_0-10-11-12-16-19_wordcuts.jsonl 1e-6 > reprice_e57b.log 2>&1
$PY rcg_dump.py u12 0,1,31,37,59,65 600 > rcg_dump_u12c.log 2>&1
$PY reprice_dump.py dump_u12_0-1-31-37-59-65.jsonl 1e-6 > reprice_u12c.log 2>&1
$PY rcg_dump.py e57 1,4,11,14,16,19 600 --nomulti --nolincuts > rcg_dump_e57c.log 2>&1
$PY reprice_dump.py dump_e57_1-4-11-14-16-19_wordcuts.jsonl 1e-6 > reprice_e57c.log 2>&1
