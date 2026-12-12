"""EXACT upper bound 43.5 on the fractional POVM cover at G = I (with step14):
(1) every one of the 495 master columns is feasible at I exactly: 405 by special-line
decompositions (step14), the rest by one of the 18 exact rank-one decompositions of
step8 whose vectors are each orthogonal to a ray of EVERY word of the column;
(2) a rational primal solution x >= 0 of the master LP with sum x = 87/2 covering
every word at least once (exact)."""
import os, sys, json
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np
from scipy.optimize import linprog
import n3lib as L
import step3_columns_exactI as S3
import verify_exact_n3 as VX
af, ae = L.config_exact(); gen = L.Gen(ae)
cols = [int(c, 16) for c in json.load(open(os.path.join(ROOT, 'round2/anystate/results/unresolved_cg2.json')))['final_columns_hex']]
s8 = json.load(open(os.path.join(HERE, 'step8_exact18.json')))
decs = []
for ws, rec in s8['words'].items():
    assert rec['ok']
    decs.append([[(Fr(p), Fr(q)) for p, q in t['v']] for t in rec['terms']])
srays = [[(Fr(t[0]), Fr(t[1])) for t in r] for B in ae for r in B]
def word_rays(w): return [srays[3*x + o] for x, o in enumerate(gen.words[w])]
gc = [S3.gram_coords(v) for v in gen.lines_e]; Gf = np.array(gc, dtype=float).T
n_lines_ok, n_dec_ok, bad = 0, 0, []
for c in cols:
    ls = [g for g in range(gen.nl) if (gen.masks[g] & c) == c]
    done = False
    if ls:
        r = linprog(np.zeros(len(ls)), A_eq=Gf[:, ls], b_eq=np.array(S3.TARGET, float), bounds=(0, None), method='highs-ds')
        if r.status == 0:
            supp = [ls[k] for k in range(len(ls)) if r.x[k] > 1e-12]
            x = S3.exact_solve([gc[g] for g in supp], S3.TARGET) if len(supp) <= 9 else None
            if x is not None and all(t >= 0 for t in x):
                for i in range(9): assert sum(x[k]*gc[g][i] for k, g in enumerate(supp)) == S3.TARGET[i]
                n_lines_ok += 1; done = True
    if not done:
        ws = [i for i in range(gen.nw) if (c >> i) & 1]
        for dec in decs:
            if all(any(VX.inner(a, v) == VX.Z0 for a in word_rays(w)) for v in dec for w in ws):
                n_dec_ok += 1; done = True; break
    if not done: bad.append(hex(c))
# exact primal
A = np.zeros((gen.nw, len(cols)))
for j, c in enumerate(cols):
    for i in range(gen.nw):
        if (c >> i) & 1: A[i, j] = 1
r = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(gen.nw), bounds=(0, None), method='highs-ds')
xq = [Fr(v).limit_denominator(64) for v in r.x]
cover_ok = all(sum((xq[j] for j, c in enumerate(cols) if (c >> i) & 1), Fr(0)) >= 1 for i in range(gen.nw))
out = {'n_cols': len(cols), 'feasible_by_special_lines': n_lines_ok, 'feasible_by_step8_decomposition': n_dec_ok,
       'not_certified': bad, 'primal_sum': str(sum(xq, Fr(0))), 'primal_nonneg': all(t >= 0 for t in xq), 'primal_covers_all_words': cover_ok,
       'exact_upper_bound_43.5': (not bad) and cover_ok and sum(xq, Fr(0)) == Fr(87, 2) and all(t >= 0 for t in xq),
       'label': 'exact (rational arithmetic); numerics only to find candidates'}
json.dump(out, open(os.path.join(HERE, 'step15_exact_upper.json'), 'w'), indent=1)
print(json.dumps(out))
