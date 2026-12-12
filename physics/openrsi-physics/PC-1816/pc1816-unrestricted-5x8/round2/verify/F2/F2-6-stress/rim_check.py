#!/usr/bin/env python3
"""Are the band-decomposition pieces (rim2, rimlow, up2rim, upper2, upcore1, up2core)
non-empty inside the 552-cut outer polytope W' intersected with the PSD cone, and do
they reach outside the certified ball ||3G - I||_F <= 1/5?  Numerical (cvxpy/Clarabel).
For each piece: maximal slack of its extra half-spaces, and the maximum of
||3G - I||_F approximated from below by maximising linear functionals <D, 3G - I>
over NDIR random unit directions D (any value > 0.2 proves the piece leaves the ball,
numerically)."""
import json
import os
import sys

import numpy as np
import cvxpy as cp

F2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, F2)
from oracle import hmat, hvec  # noqa: E402

NDIR = 40
cuts = [hmat(c['H']) for c in json.load(open(os.path.join(F2, 'data', 'wcuts_exact_c1_float.json')))['cuts']]


def piece(extra):
    G = cp.Variable((3, 3), hermitian=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    cons += [cp.real(cp.trace(H @ G)) >= 0 for H in cuts]
    return G, cons


def run(tag, extra_file):
    ex = [hmat(x) for x in json.load(open(extra_file))] if extra_file else []
    G, cons = piece(ex)
    s = cp.Variable()
    cs = cons + [cp.real(cp.trace(X @ G)) / np.linalg.norm(X) >= s for X in ex]
    pr = cp.Problem(cp.Maximize(s), cs + [s <= 1])
    pr.solve(solver=cp.CLARABEL)
    slack = float(s.value) if pr.status in ('optimal', 'optimal_inaccurate') else None
    status = pr.status
    hard = cons + [cp.real(cp.trace(X @ G)) >= 0 for X in ex]
    rng = np.random.default_rng(1)
    best = -1.0
    bestG = None
    G33 = []
    I3 = np.eye(3) / 3
    for k in range(NDIR):
        D = hmat(rng.normal(size=9))
        D = D - np.trace(D).real / 3 * np.eye(3)
        D = D / np.linalg.norm(D)
        pr2 = cp.Problem(cp.Maximize(3 * cp.real(cp.trace(D @ (G - I3)))), hard)
        pr2.solve(solver=cp.CLARABEL)
        if pr2.status not in ('optimal', 'optimal_inaccurate'):
            break
        Gv = G.value
        nrm = float(np.linalg.norm(3 * Gv - np.eye(3)))
        G33.append(float(Gv[2, 2].real))
        if nrm > best:
            best, bestG = nrm, Gv
    return {'tag': tag, 'status': status, 'max_min_normalised_slack': slack,
            'max_dist_3G_minus_I_found': best, 'G33_range_at_extreme_points': [min(G33), max(G33)] if G33 else None,
            'farthest_G_hvec': [float(v) for v in hvec(bestG)] if bestG is not None else None}


if __name__ == '__main__':
    out = []
    for tag in ['rim2', 'rimlow', 'up2rim', 'upper2', 'upcore1', 'up2core', 'upper']:
        r = run(tag, os.path.join(F2, 'data', 'extra_%s.json' % tag))
        print(json.dumps(r), flush=True)
        out.append(r)
    r = run('whole_Wprime', None)
    print(json.dumps(r), flush=True)
    out.append(r)
    json.dump(out, open(os.path.join(OUT, 'rim_check.json'), 'w'), indent=1)
