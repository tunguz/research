#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/K/K5-coverage
$PY -B two_row_exact.py v5 v4 cv5 cv4 cv6 e25 e35 pc1 pc0 > logs/two_row_exact.log 2>&1
$PY -B -c "
import sys; sys.argv=['x','C','cv4','cv6']
import indep_search as M
import numpy as np, json, os, indep as I
Gd = I.fib_grid(3000, 0.37); Gp = I.fib_grid(30000, 1.1); Gh = I.fib_grid(200000, 2.3)
out=dict(spectra=[])
for lab in ['cv4','cv6']:
    rec = M.run_spectrum(lab, M.SPECTRA[lab], seeds=(1, 2), Ks=(3, 5), Gd=Gd, Gp=Gp, Gh=Gh)
    out['spectra'].append(rec)
    json.dump(out, open('results/indep_C.json','w'), indent=1)
" > logs/indep_C.log 2>&1
