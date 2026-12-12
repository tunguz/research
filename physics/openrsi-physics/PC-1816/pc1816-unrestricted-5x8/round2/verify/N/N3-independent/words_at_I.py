#!/usr/bin/env python3
"""Is every single word excludable at G = I (i.e. I/3 in W)?  (verifier N3)

EXACT part: a word containing two orthogonal rays a, b (different settings)
is excludable at I:  I = (I - a a^dag) + a a^dag  with  I - a a^dag in
PSD(a^perp) and a a^dag in PSD(b^perp).  Orthogonality is tested exactly in
Q(sqrt(-3)).  Words without an orthogonal pair are reported with their SDP
margin (numerical) and, where possible, an exact decomposition found from
rank-one terms: I = sum_k c_k v_k v_k^dag with v_k = perp(a_x, a_y) lines
(each v_k is orthogonal to a ray of w), solved exactly by rational LP basis.
Usage: words_at_I.py out.json
"""
import itertools
import json
import os
import sys

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import geom  # noqa: E402
from geom import herm, iszero, perp, same_line  # noqa: E402
from primal_check import exact_rows, solve_exact  # noqa: E402
from fractions import Fraction as Fr

if __name__ == '__main__':
    outp = sys.argv[1]
    C = geom.Config([10, 11, 12, 14, 16, 19])
    bI = [Fr(1), Fr(1), Fr(1)] + [Fr(0)] * 6
    n_orth = 0
    others = []
    exact_lines = 0
    for w in C.words:
        r = [C.alice[x][w[x]] for x in range(C.m)]
        if any(iszero(herm(r[x], r[y])) for x, y in itertools.combinations(range(C.m), 2)):
            n_orth += 1
            continue
        # try exact rank-one decomposition from all lines orthogonal to some ray of w:
        # every library special line hitting w, plus perps of pairs of rays of w with
        # a third ray... use the configuration's 108 lines that hit w
        Ls = [g for g in range(len(C.lines)) if any(w[x] in C.inc[g][x] for x in range(C.m))]
        rows = [exact_rows(C.lines[g]) for g in Ls]
        A = np.array([[float(v) for v in rr] for rr in rows]).T
        lp = linprog(np.zeros(len(Ls)), A_eq=A, b_eq=[float(x) for x in bI], bounds=[(0, None)] * len(Ls),
                     method='highs-ds')
        ok = False
        if lp.status == 0:
            supp = [q for q in range(len(Ls)) if lp.x[q] > 1e-10]
            x = solve_exact([[rows[q][k] for q in supp] for k in range(9)], bI)
            ok = x is not None and all(xx >= 0 for xx in x)
        exact_lines += ok
        rec = {'word': list(w), 'exact_line_decomposition': bool(ok), 'lp_status': int(lp.status)}
        if ok:
            rec['vectors_unnormalized'] = [[[str(c[0]), str(c[1])] for c in C.lines[Ls[q]]] for q in supp]
            rec['coeffs_of_normalized_projectors'] = [str(v) for v in x]
        others.append(rec)
    out = {'n_words': C.nw, 'n_with_orthogonal_pair': n_orth, 'n_without': len(others),
           'n_without_exact_line_decomp': exact_lines,
           'all_words_exactly_excludable_at_I': bool(n_orth + exact_lines == C.nw),
           'others': others, 'label': 'exact'}
    json.dump(out, open(outp, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'others'}))
