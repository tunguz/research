"""Upper-bound side of 'fractional cover of the 126 test words = 43.5':
re-decide every final column of the track's cg_sub_02456.json with the
independent oracle (indep.py) plus a primal decomposition, and re-solve the
covering LP over the verified columns.  Also checks, in exact rationals, that
the claimed dual weights (P435 weights / 24) sum to 87/2 and give every final
column weight <= 1.  Numerical (except the rational bookkeeping)."""
import json
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

import indep

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'

if __name__ == '__main__':
    src = sys.argv[1] if len(sys.argv) > 1 else TR + '/cg_sub_02456.json'
    t0 = time.time()
    geo = indep.Geo(indep.alice_bases())
    widx = {w: i for i, w in enumerate(geo.words)}
    P = json.load(open(TR + '/cert_P435.json'))
    test = [tuple(w) for w in P['test_set']]
    wts = P['weights']
    order = sorted(range(len(test)), key=lambda i: widx[test[i]])
    W0 = [widx[test[i]] for i in order]
    wt = [wts[i] for i in order]
    assert len(W0) == 126 and len(set(W0)) == 126
    d = json.load(open(src))
    assert d['orbits'] == [0, 2, 4, 5, 6] and d['n_words'] == 126
    cols = [int(h, 16) for h in d['cols']]
    out = {'source': src, 'n_cols': len(cols)}
    verd = []
    worst_res = 0.0
    nonfeas = []
    for j, c in enumerate(cols):
        T = 0
        loc = indep.bits(c)
        for i in loc:
            T |= 1 << W0[i]
        E = geo.E_of(T)
        v, val, info = geo.decide(E)
        verd.append(v)
        if v is not True:
            nonfeas.append({'col': j, 'size': len(loc), 'verdict': str(v), 'value': val, 'info': info})
            print('column %d (size %d) NOT feasible by independent oracle: %s' % (j, len(loc), nonfeas[-1]), flush=True)
        if len(loc) > 1:
            pr = geo.primal(E)
            worst_res = max(worst_res, pr.get('residual', np.inf))
            if pr.get('residual', np.inf) > 1e-6 or pr.get('min_x', 0) < -1e-7 or pr.get('min_eig_Y', 0) < -1e-7:
                print('column %d primal check weak: %s' % (j, pr), flush=True)
    out['independent_verdicts'] = {str(k): verd.count(k) for k in set(verd)}
    out['worst_primal_residual'] = worst_res
    out['not_feasible'] = nonfeas
    sizes = sorted(set(bin(c).count('1') for c in cols))
    out['column_sizes'] = sizes
    # LP over the verified-feasible columns only
    good = [c for c, v in zip(cols, verd) if v is True]
    A = np.zeros((126, len(good)))
    for j, c in enumerate(good):
        for i in indep.bits(c):
            A[i, j] = 1
    res = linprog(np.ones(len(good)), A_ub=-A, b_ub=-np.ones(126), bounds=(0, None), method='highs')
    out['lp_value_verified_columns'] = res.fun
    out['lp_support'] = int((res.x > 1e-9).sum())
    print('LP over %d independently verified columns: %.9f (support %d)' % (len(good), res.fun, out['lp_support']), flush=True)
    # exact dual check
    mu = [Fraction(w, 24) for w in wt]
    tot = sum(mu)
    mx = max(sum(mu[i] for i in indep.bits(c)) for c in cols)
    out['dual_sum'] = str(tot)
    out['dual_max_over_final_columns'] = str(mx)
    print('claimed dual: sum %s, max over final columns %s' % (tot, mx), flush=True)
    # per-orbit weights by word tuple
    out['weight_values'] = sorted(set(wt))
    out['time_s'] = time.time() - t0
    json.dump(out, open('indep_cgcols.json', 'w'), indent=1)
    print('done %.0fs' % (time.time() - t0))
