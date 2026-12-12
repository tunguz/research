#!/usr/bin/env python3
"""Controls for the independent pricing pipeline (indep.py), F2-5 stress.
 positive: at G = I/3 (rho <= 1e-7) the seven-basis configuration has fractional
           cover 7: (a) the track's 7-set integer cover (fixed_I.json int columns
           re-derived here as the I/3-feasible closures of its columns) covers all
           words, every column feasible at I/3 by our oracle; (b) the symmetrised
           I/3 dual mu_sym_I_as_mu.json has max weight 1 at I/3 (Farley 7).
 negative: (c) the r = 0.08 dual priced at r = 0.1 must exceed 1;
           (d) a scaled dual 1.1*mu must give max weight 1.1 (> 1).
Numerical.  Writes results/controls.json."""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep  # noqa: E402

T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'

if __name__ == '__main__':
    t0 = time.time()
    geo = indep.Geo()
    orc = indep.Rho(geo, None)
    out = {}
    # (a) columns of the track's I/3 run: re-derive closures, check feasibility at I/3, LP over them
    d = json.load(open(os.path.join(T, 'fixed_I.json')))
    cols = []
    nfeas = 0
    for h in d['cols']:
        c = int(h, 16)
        E = (1 << geo.ng) - 1
        x = c
        while x:
            low = x & -x
            E &= geo.elig[low.bit_length() - 1]
            x ^= low
        r = orc.rho(E)
        if r <= 1e-6:
            nfeas += 1
            cols.append(geo.closure(E))
    rows, cs = [], []
    for j, W in enumerate(cols):
        rows += W
        cs += [j] * len(W)
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cs)), shape=(geo.nw, len(cols)))
    covered = int(np.sum(np.asarray(A.sum(axis=1)).ravel() > 0))
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(geo.nw), bounds=(0, None), method='highs')
    out['a_track_I_columns'] = len(d['cols'])
    out['a_feasible_at_I_by_indep_oracle'] = nfeas
    out['a_words_covered'] = covered
    out['a_LP_over_these_columns'] = float(res.fun) if res.status == 0 else None
    # integer cover sizes check (greedy)
    # (b) symmetrised I/3 dual
    mu = indep.load_mu(os.path.join(T, 'mu_sym_I_as_mu.json'), geo.nw)
    best, bestE, Tw, nodes = indep.price(geo, mu, orc, 0.0, tol=1e-7)
    out['b_mu_sym_I_sum'] = float(mu.sum())
    out['b_max_weight_at_I'] = best
    out['b_farley'] = float(mu.sum() / max(1, best))
    # (c) negative: 0.08 dual at r = 0.1
    mu8 = indep.load_mu(os.path.join(T, 'region_ball0.08.json'), geo.nw)
    best8, _, T8, _ = indep.price(geo, mu8, orc, 0.1)
    out['c_mu008_at_r010_max_weight'] = best8
    out['c_argmax'] = [int(w) for w in T8]
    # (d) negative: scaled dual
    best9, _, _, _ = indep.price(geo, 1.1 * mu8, orc, 0.08)
    out['d_scaled_mu008_max_weight'] = best9
    # robustness: radius at which the stored duals stop certifying their bound
    scan = {}
    for rr in [0.0801, 0.081, 0.082, 0.083, 0.085, 0.0875, 0.09]:
        b, _, _, _ = indep.price(geo, mu8, orc, rr)
        scan[str(rr)] = b
    out['e_mu008_radius_scan_max_weight'] = scan
    mu10 = indep.load_mu(os.path.join(T, 'piece_ball010.json'), geo.nw)
    scan = {}
    for rr in [0.0999, 0.1, 0.1001, 0.101, 0.102, 0.105]:
        b, _, _, _ = indep.price(geo, mu10, orc, rr)
        scan[str(rr)] = b
    out['f_mu010piece_radius_scan_max_weight'] = scan
    out['solver_failures'] = len(orc.fail)
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(HERE, 'results', 'controls.json'), 'w'), indent=1)
    print(json.dumps(out))
