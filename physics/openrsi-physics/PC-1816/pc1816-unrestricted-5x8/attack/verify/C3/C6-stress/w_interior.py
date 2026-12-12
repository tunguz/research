"""Per-word and joint W tests at G = I/3 for the 4-MUB configuration (numerical SDP, Clarabel).
(1) For every word w and each of 16 directions D (+-orthonormal basis of traceless Hermitian),
    t_w(D) = max t s.t. I/3 + t D in K_w.   min_w t_w(D) > 0 for all 16 D  ==>  W contains a
    cross-polytope neighbourhood of I/3 in the trace-1 slice (W != {I/3}).
(2) Joint support function of W (all 81 words) in the same 16 directions + random directions.
"""
import json, sys, time
import numpy as np
import cvxpy as cp
from mub_common import *

check_mub()
HB = herm_basis()
I3 = np.eye(3) / 3


def max_t(words, D, tcap=1.0):
    t = cp.Variable()
    G = I3 + t * D
    cons = [t <= tcap]
    for w in words:
        acc = 0
        for x in range(4):
            Y = cp.Variable((2, 2), hermitian=True)
            U = PLANES[x][w[x]]
            acc = acc + U @ Y @ U.conj().T
            cons.append(Y >> 0)
        cons.append(acc == G)
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.status, (None if t.value is None else float(t.value))


if __name__ == '__main__':
    out = {'per_word': {}, 'joint': {}}
    dirs = []
    for k, B in enumerate(HB):
        dirs.append(('+%d' % k, B)); dirs.append(('-%d' % k, -B))
    t0 = time.time()
    mins = {}
    for w in WORDS:
        rec = {}
        for nm, D in dirs:
            st, tv = max_t([w], D)
            rec[nm] = (st, tv)
            mins[nm] = min(mins.get(nm, 9), tv if tv is not None else -9)
        out['per_word'][''.join(map(str, w))] = rec
    print('per-word done %.0fs' % (time.time() - t0), flush=True)
    print('min over words of t_w(D):', {k: round(v, 6) for k, v in mins.items()}, flush=True)
    worst = sorted(((min(v[1] for v in rec.values()), w) for w, rec in out['per_word'].items()))[:12]
    print('12 words with smallest min_D t_w(D):', worst, flush=True)
    for nm, D in dirs:
        st, tv = max_t(WORDS, D)
        out['joint'][nm] = (st, tv)
        print('joint', nm, st, tv, flush=True)
    rng = np.random.default_rng(1)
    for r in range(8):
        c = rng.normal(size=8); c /= np.linalg.norm(c)
        D = sum(ci * B for ci, B in zip(c, HB))
        st, tv = max_t(WORDS, D)
        out['joint']['rand%d' % r] = (st, tv)
        print('joint rand', r, st, tv, flush=True)
    out['min_per_word'] = mins
    json.dump(out, open('w_interior.json', 'w'), indent=1)
    print('done %.0fs' % (time.time() - t0))
