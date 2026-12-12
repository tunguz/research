#!/usr/bin/env python3
"""Where do the band/clique pieces sit relative to the certified ball
||3G - I||_F <= 0.2?  For each piece R = {Tr G = 1, Tr(H G) >= 0 : cuts + extra}:
  * min ||3G - I||_F over R (SOCP, CVXPY/Clarabel),
  * a lower bound on max ||3G - I||_F over R (vertices from random-direction LPs, HiGHS),
  * an upper bound on max ||3G - I||_F over R (coordinate box from 18 LPs),
  * min and max of G33 over R.
Numerical (floating point).  Usage: region_extent.py OUT.json
"""
import json
import os
import sys

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from oracle import hmat, hvec, TW  # noqa: E402

C552 = os.path.join(HERE, 'data', 'wcuts_exact_c1_float.json')
C504 = os.path.join(HERE, 'data', 'wcuts_c1.json')
PIECES = {
    'upper2': (C552, 'extra_upper2.json'), 'upcore1': (C552, 'extra_upcore1.json'),
    'up2core': (C552, 'extra_up2core.json'), 'rim2': (C552, 'extra_rim2.json'),
    'rimlow': (C552, 'extra_rimlow.json'), 'up2rim': (C552, 'extra_up2rim.json'),
    'upper': (C552, 'extra_upper.json'),
    'side_d002': (C504, 'extra_side_d002.json'), 'top_d002': (C504, 'extra_top_d002.json'),
    'whole_W552': (C552, None),
}
SW = np.sqrt(TW)
c0 = hvec(np.eye(3) / 3)


def polytope(cutsf, extraf):
    Hs = [hmat(c['H']) for c in json.load(open(cutsf))['cuts']]
    if extraf:
        Hs += [hmat(x) for x in json.load(open(os.path.join(HERE, 'data', extraf)))]
    A = np.array([hvec(H / np.linalg.norm(H)) * TW for H in Hs])    # A g >= 0
    return A


def lp(obj, A):
    r = linprog(-obj, A_ub=-A, b_ub=np.zeros(len(A)), A_eq=[[1, 1, 1, 0, 0, 0, 0, 0, 0]], b_eq=[1],
                bounds=[(None, None)] * 9, method='highs')
    return r.x if r.status == 0 else None


def dist(g):
    return float(3 * np.linalg.norm(SW * (g - c0)))


def main():
    import cvxpy as cp
    rng = np.random.default_rng(1)
    out = {}
    for name, (cf, ef) in PIECES.items():
        A = polytope(cf, ef)
        g = cp.Variable(9)
        prob = cp.Problem(cp.Minimize(cp.norm(3 * cp.multiply(SW, g - c0))),
                          [A @ g >= 0, cp.sum(g[:3]) == 1])
        prob.solve(solver='CLARABEL')
        dmin = float(prob.value) if prob.status == 'optimal' else None
        # box
        lo, hi = np.zeros(9), np.zeros(9)
        for k in range(9):
            e = np.zeros(9)
            e[k] = 1
            xa = lp(e, A)
            xb = lp(-e, A)
            hi[k] = xa[k] if xa is not None else np.nan
            lo[k] = xb[k] if xb is not None else np.nan
        dev = np.maximum(np.abs(lo - c0), np.abs(hi - c0))
        box_ub = float(3 * np.sqrt(np.sum(TW * dev ** 2)))
        # vertex sampling (random directions, plus directions away from I/3)
        best = 0.0
        far = 0
        nv = 300
        for t in range(nv):
            d = rng.normal(size=9)
            d[:3] -= d[:3].mean()
            x = lp(d * TW, A)
            if x is None:
                continue
            dd = dist(x)
            best = max(best, dd)
            far += dd > 0.2
        out[name] = {'cuts_file': os.path.basename(cf), 'extra': ef, 'n_halfspaces': int(len(A)),
                     'min_dist_3G_minus_I': dmin, 'max_dist_vertex_sample_lower_bound': best,
                     'vertex_samples': nv, 'vertex_samples_beyond_0.2': int(far),
                     'max_dist_box_upper_bound': box_ub,
                     'G33_range': [float(lo[2]), float(hi[2])],
                     'abs_ReG13_max': float(max(abs(lo[5]), abs(hi[5]))),
                     'inside_certified_ball_r0.2': (box_ub <= 0.2) if box_ub == box_ub else None}
        print(name, json.dumps(out[name]), flush=True)
    json.dump(out, open(sys.argv[1], 'w'), indent=1)


if __name__ == '__main__':
    main()
