#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/N/N2-stress
$PY reprice_dump.py dump_u12_0-19-21-23-43-49_wordcuts.jsonl 1e-6 > reprice_u12b.log 2>&1
$PY rcg_dump.py real2 0,8,22,23,24,25 600 --nomulti --nolincuts > rcg_dump_real2.log 2>&1
$PY reprice_dump.py dump_real2_0-8-22-23-24-25_wordcuts.jsonl 1e-6 > reprice_real2.log 2>&1
$PY rcg_dump.py e57 0,10,11,13,18,21 600 --nomulti --nolincuts > rcg_dump_e57d.log 2>&1
$PY reprice_dump.py dump_e57_0-10-11-13-18-21_wordcuts.jsonl 1e-6 > reprice_e57d.log 2>&1
