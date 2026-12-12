#!/usr/bin/env python3
"""EXACT check (verifier N3) that the 18 words with no decomposition by the
configuration's special lines are still excludable at G = I:
I = sum_k c_k u_k u_k^dag with every u_k orthogonal to some ray of the word
(u_k in a_x^perp, so u_k u_k^dag in PSD(a_x^perp)).  Candidate u_k =
perp(a_x, e) for auxiliary vectors e with small Z[w] entries; HiGHS vertex,
then the support system re-solved and checked in exact rational arithmetic.
Usage: hard_words_exact.py out.json"""
import itertools, json, os, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import geom
from geom import perp, is_zero_vec, ROOT6, ZERO, herm, iszero
from primal_check import exact_rows, solve_exact

C = geom.Config([10, 11, 12, 14, 16, 19])
d = json.load(open(os.path.join(HERE, 'words_at_I.json')))
hard = [tuple(o['word']) for o in d['others'] if not o['exact_line_decomposition']]
vals = [ZERO] + ROOT6 + [(Fr(2), Fr(0)), (Fr(-2), Fr(0))] + [geom.add(ROOT6[i], ROOT6[j]) for i in range(6) for j in range(i + 1, 6)]
aux = []
for t in itertools.product(range(len(vals)), repeat=3):
    v = tuple(vals[k] for k in t)
    if not is_zero_vec(v):
        aux.append(v)
bI = [Fr(1)] * 3 + [Fr(0)] * 6
res = {}
for w in hard:
    r = [C.alice[x][w[x]] for x in range(6)]
    cands, keys = [], set()
    for x in range(6):
        for e in aux:
            v = perp(r[x], e)
            if is_zero_vec(v):
                continue
            f = geom.normf(v)
            k = np.argmax(np.abs(f) > 1e-9)
            f = f * abs(f[k]) / f[k]
            key = tuple(np.round(np.r_[f.real, f.imag], 8))
            if key in keys:
                continue
            keys.add(key)
            cands.append(v)
    A = np.array([[float(q) for q in exact_rows(v)] for v in cands]).T
    lp = linprog(np.zeros(len(cands)), A_eq=A, b_eq=[float(q) for q in bI], bounds=[(0, None)] * len(cands), method='highs-ds')
    ok, supp, xs = False, [], None
    if lp.status == 0:
        supp = [q for q in range(len(cands)) if lp.x[q] > 1e-10]
        rows = [exact_rows(cands[q]) for q in supp]
        xs = solve_exact([[rows[i][k] for i in range(len(supp))] for k in range(9)], bI)
        ok = xs is not None and all(xx >= 0 for xx in xs)
        if ok:
            S = [sum(xs[i] * rows[i][k] for i in range(len(supp))) for k in range(9)]
            ok = ok and (S == bI) and all(any(iszero(herm(r[x], cands[q])) for x in range(6)) for q in supp)
    res[str(w)] = {'ncands': len(cands), 'lp_status': int(lp.status), 'exact_decomposition': bool(ok), 'support': len(supp),
                   'vectors_unnormalized': [[[str(c[0]), str(c[1])] for c in cands[q]] for q in supp] if ok else None,
                   'coeffs_of_normalized_projectors': [str(x) for x in xs] if ok else None}
    print(w, len(cands), lp.status, ok, len(supp), flush=True)
out = {'n_hard': len(hard), 'n_exact': sum(v['exact_decomposition'] for v in res.values()), 'words': res,
       'label': 'exact', 'number_field': 'Q(sqrt(-3)); entries as [p, q] meaning p + q*i*sqrt(3)'}
json.dump(out, open(sys.argv[1], 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'words'}))
