#!/usr/bin/env python3
"""Independent two-sided check of the fixed-state fractional cover 34 at
Q3 = diag(.30833,.30833,.38334) (claim F2-4), with indep_geom only.
Upper bound: re-solve the cover LP over the track's stored columns and check every
column in the LP support (and the MILP integer cover) for feasibility at G.
Lower bound: the stored dual mu is 1 on 3 words (H) and 1/2 on 62 words (S);
max_T mu(T) <= 1 over feasible T  <=>  every pair {h, x} (h in H, x in H u S) is
infeasible and every triple inside S is infeasible.  Checked pair by pair, then
on all triangles of the S-compatibility graph.  Numerical.
Usage: check_q3.py OUT.json"""
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_geom import Geo, hmat  # noqa: E402

SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


if __name__ == '__main__':
    out = sys.argv[1]
    t0 = time.time()
    g = Geo()
    d = json.load(open(os.path.join(SRC, 'fixed_Q3.json')))
    G = hmat(d['G_hvec'])
    cols = [int(h, 16) for h in d['cols']]
    nw = 2187
    rows, cs = [], []
    for j, c in enumerate(cols):
        b = bits(c)
        rows += b
        cs += [j] * len(b)
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cs)), shape=(nw, len(cols)))
    lp = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs')
    supp = [j for j in range(len(cols)) if lp.x[j] > 1e-9]
    mi = milp(np.ones(len(cols)), constraints=LinearConstraint(A, lb=np.ones(nw), ub=np.inf),
              integrality=np.ones(len(cols)), bounds=Bounds(0, 1), options={'time_limit': 120})
    isupp = [j for j in range(len(cols)) if mi.x is not None and mi.x[j] > 0.5]
    check_cols = sorted(set(supp) | set(isupp))
    colres = {}
    for j in check_cols:
        r = g.dist(bits(cols[j]), G)
        colres[j] = {'size': len(bits(cols[j])), 'd': r['d'], 'nL': r['nL'], 'nP': r['nP'], 'status': r['status']}
    max_col_d = max(v['d'] for v in colres.values())
    print('LP over stored cols %.6f, support %d, MILP %s (%d cols), max col dist %.2e  %.0fs' % (
        lp.fun, len(supp), mi.fun, len(isupp), max_col_d, time.time() - t0), flush=True)
    mu = {int(k): v for k, v in d['mu'].items()}
    Hw = [w for w, v in mu.items() if abs(v - 1) < 1e-6]
    Sw = [w for w, v in mu.items() if abs(v - 0.5) < 1e-6]
    assert len(Hw) + len(Sw) == len(mu), 'unexpected dual values'
    pair_res = []
    for h in Hw:
        for x in Hw + Sw:
            if x == h or (x in Hw and x < h):
                continue
            r = g.dist([h, x], G)
            pair_res.append({'u': h, 'v': x, 'd': r['d'], 'margin': r['margin']})
    min_heavy_pair_d = min(p['d'] for p in pair_res)
    print('heavy pairs %d, min d %.2e, min margin %.2e  %.0fs' % (len(pair_res), min_heavy_pair_d,
          min(p['margin'] for p in pair_res), time.time() - t0), flush=True)
    compat = set()
    spairs = []
    for u, v in itertools.combinations(Sw, 2):
        r = g.dist([u, v], G)
        spairs.append({'u': u, 'v': v, 'd': r['d'], 'margin': r['margin']})
        if r['d'] <= 1e-6:
            compat.add((u, v))
    print('S pairs %d, compatible (d<=1e-6) %d, borderline (1e-6<d<1e-4) %d  %.0fs' % (
        len(spairs), len(compat), sum(1 for p in spairs if 1e-6 < p['d'] < 1e-4), time.time() - t0), flush=True)
    adj = {w: set() for w in Sw}
    for u, v in compat:
        adj[u].add(v)
        adj[v].add(u)
    tri = []
    for u, v in compat:
        for x in adj[u] & adj[v]:
            if x > max(u, v):
                r = g.dist([u, v, x], G)
                tri.append({'w': [u, v, x], 'd': r['d'], 'margin': r['margin']})
    min_tri_d = min((t['d'] for t in tri), default=None)
    print('triangles %d, min d %s  %.0fs' % (len(tri), min_tri_d, time.time() - t0), flush=True)
    res = {'label': 'numerical (independent CVXPY/Clarabel oracle)', 'point': 'Q3', 'G_hvec': d['G_hvec'],
           'lp_over_stored_cols': lp.fun, 'lp_support': len(supp), 'milp': mi.fun, 'milp_cols': len(isupp),
           'checked_cols': {str(k): v for k, v in colres.items()}, 'max_col_dist': max_col_d,
           'dual_sum': sum(mu.values()), 'H': Hw, 'S_size': len(Sw),
           'heavy_pairs': len(pair_res), 'min_heavy_pair_d': min_heavy_pair_d,
           'S_pairs': len(spairs), 'S_compatible_pairs': len(compat),
           'S_borderline_pairs': sum(1 for p in spairs if 1e-6 < p['d'] < 1e-4),
           'min_S_pair_d_over_incompatible': min((p['d'] for p in spairs if p['d'] > 1e-6), default=None),
           'triangles_checked': len(tri), 'min_triangle_d': min_tri_d,
           'triangles_feasible': sum(1 for t in tri if t['d'] <= 1e-6),
           'time': round(time.time() - t0, 1)}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'checked_cols'}), flush=True)
