#!/usr/bin/env python3
"""Step 3: the face {G in W : G33 = 1/3}.
Reduction (exact argument, see results.json): for each Gell-Mann direction u in the
plane {Tr = 0, D33 = 0} the support of the face in direction u is attained at a point
invariant under the stabiliser of u, and those points reduce to the line I/3 + t u
once the diagonal line (lambda3) is known to meet the face only at I/3.  So the face is
{I/3} iff the 14 lines I/3 + t(+-lambda_k), k = 1..7, meet W only at t = 0.
Computed: T(I/3, +-lambda_k) = min_w max{t : I/3 + t lambda_k in K(w)}.
Supplementary scaling: lines from B_eps = diag(g,g,1/3+eps) (in W by the segment
result) along +-lambda_k, eps = 1e-2 .. 1e-8 (exact supports for lambda1, lambda3;
lower bounds for the others), plus a golden-section over the lambda3 offset for
lambda4 / lambda5 (exact supports by the reduction)."""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from vcommon import *


def gm():
    L = {}
    E = lambda i, j, z: (lambda M: (M.__setitem__((i, j), z), M.__setitem__((j, i), np.conj(z)), M)[2])(np.zeros((3, 3), complex))
    L['l1'] = E(0, 1, 1)
    L['l2'] = E(0, 1, -1j)
    L['l3'] = np.diag([1, -1, 0]).astype(complex)
    L['l4'] = E(0, 2, 1)
    L['l5'] = E(0, 2, -1j)
    L['l6'] = E(1, 2, 1)
    L['l7'] = E(1, 2, -1j)
    return L


L = gm()


def line_interval(B, D):
    """W cap {B + t D}: [max_w t_w^-, min_w t_w^+] via per-word SDPs."""
    hi = np.inf; lo = -np.inf; whi = wlo = None; sts = set()
    for w in range(NW):
        tp, s1 = ray_exit(WORDS[w], B, D)
        tm, s2 = ray_exit(WORDS[w], B, -D)
        sts.add(s1); sts.add(s2)
        if tp < hi:
            hi, whi = tp, w
        if -tm > lo:
            lo, wlo = -tm, w
    return lo, hi, whi, wlo, sorted(sts)


out = {'lines_through_I3': {}, 'slack_lines': {}, 'golden': {}}
t0 = time.time()
I3 = np.eye(3, dtype=complex) / 3
for k, D in L.items():
    lo, hi, whi, wlo, sts = line_interval(I3, D)
    out['lines_through_I3'][k] = {'t_min': lo, 't_max': hi, 'word_hi': WORDS[whi], 'word_lo': WORDS[wlo], 'statuses': sts}
    print('I3 line', k, lo, hi, sts, '%.0fs' % (time.time() - t0), flush=True)
json.dump(out, open(os.path.join(HERE, 'step3_minface.json'), 'w'), indent=1)

for eps in [1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8]:
    d = 1 / 3 + eps
    g = (1 - d) / 2
    B = np.diag([g, g, d]).astype(complex)
    rec = {}
    for k, D in L.items():
        lo, hi, whi, wlo, sts = line_interval(B, D)
        rec[k] = {'t_min': lo, 't_max': hi, 'statuses': sts}
    out['slack_lines'][str(eps)] = rec
    print('eps', eps, {k: (round(v['t_min'], 12), round(v['t_max'], 12)) for k, v in rec.items()}, '%.0fs' % (time.time() - t0), flush=True)
    json.dump(out, open(os.path.join(HERE, 'step3_minface.json'), 'w'), indent=1)

# golden-section over the lambda3 offset delta for lambda4 and lambda5 (exact supports by the reduction)
phi = (np.sqrt(5) - 1) / 2
for eps in [1e-3, 1e-5, 1e-7]:
    d = 1 / 3 + eps
    g = (1 - d) / 2
    B = np.diag([g, g, d]).astype(complex)
    dlo = out['slack_lines'][str(eps)]['l3']['t_min']; dhi = out['slack_lines'][str(eps)]['l3']['t_max']
    for k in ('l4', 'l5'):
        f = lambda x: line_interval(B + x * L['l3'], L[k])[1]
        a, b = dlo, dhi
        c1 = b - phi * (b - a); c2 = a + phi * (b - a)
        f1, f2 = f(c1), f(c2)
        for it in range(18):
            if f1 < f2:
                a, c1, f1 = c1, c2, f2
                c2 = a + phi * (b - a); f2 = f(c2)
            else:
                b, c2, f2 = c2, c1, f1
                c1 = b - phi * (b - a); f1 = f(c1)
        best = max(f1, f2)
        out['golden'][f'{k}_eps{eps}'] = {'support_t': best, 'delta_at_max': (a + b) / 2, 'delta_range': [dlo, dhi],
                                          't_at_delta0': out['slack_lines'][str(eps)][k]['t_max']}
        print('golden', k, eps, out['golden'][f'{k}_eps{eps}'], '%.0fs' % (time.time() - t0), flush=True)
        json.dump(out, open(os.path.join(HERE, 'step3_minface.json'), 'w'), indent=1)
print('done %.0fs' % (time.time() - t0))
