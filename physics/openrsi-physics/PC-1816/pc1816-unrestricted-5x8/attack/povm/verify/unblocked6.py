#!/usr/bin/env python3
"""Informational: the 144 unblocked 6-subsets of the 22-basis library (Phi_3).
Which contain one of Cabello's three 5-subsets? Fractional (LP) and integer
(MILP) library covers.  Uses lib_check.py (bilinear/physical convention)."""
import itertools, json, sys
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib_check as L

R, B, Z = L.build()
cab = [set(c) for c in ([0, 10, 13, 18, 21], [0, 11, 14, 16, 19], [0, 12, 15, 17, 20])]
rows_out = []
for S in itertools.combinations(range(22), 6):
    excl = L.exclusion_matrix(S, B, Z)
    if not excl.any(axis=1).all():
        continue
    rows = L.clause_rows(excl)
    A = np.array([[(m >> y) & 1 for y in range(22)] for m in rows], float)
    lp = linprog(np.ones(22), A_ub=-A, b_ub=-np.ones(len(rows)), bounds=[(0, 1)] * 22, method='highs')
    k, ch = L.milp_min_cover(rows, 22)
    rows_out.append({'alice': list(S), 'contains_cabello_5subset': any(c <= set(S) for c in cab),
                     'lp': round(lp.fun, 6), 'min_cover': k})
print(json.dumps({'n_unblocked': len(rows_out),
                  'n_containing_cabello': sum(r['contains_cabello_5subset'] for r in rows_out),
                  'min_cover_values': sorted({r['min_cover'] for r in rows_out}),
                  'lp_values_noncabello': sorted({r['lp'] for r in rows_out if not r['contains_cabello_5subset']}),
                  'lp_values_cabello': sorted({r['lp'] for r in rows_out if r['contains_cabello_5subset']}),
                  'noncabello_examples': [r for r in rows_out if not r['contains_cabello_5subset']][:5]}, indent=1))
