"""Upper bound 7 for every union-family cover over a region containing I/3:
find an integer cover of all 2187 words by word sets that are excludable by one Bob
setting at G = I/3 (own oracle; candidate sets = closures of the track's stored I/3
columns, re-verified), via an own ILP (scipy milp / HiGHS), plus the LP value.
usage: icover_I.py OUTJSON
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds, linprog

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-independent')
from igeom import Geo, RegionOracle  # noqa: E402

D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'


def main():
    outf = sys.argv[1]
    t0 = time.time()
    geo = Geo()
    o = RegionOracle(geo, mode='ball', r=1e-6, tol=0.0)
    full = (1 << geo.ng) - 1
    d = json.load(open(D + '/fixed_I.json'))
    sets = []
    nfe = 0
    seen = set()
    for h in d['cols']:
        c = int(h, 16)
        ws = [i for i in range(geo.nw) if (c >> i) & 1]
        E = full
        for w in ws:
            E &= geo.elig[w]
        if E in seen:
            continue
        seen.add(E)
        v = o.value(E)
        if v <= 1e-6:
            clos = [i for i in range(geo.nw) if (geo.elig[i] & E) == E]
            sets.append((clos, v))
        else:
            nfe += 1
    n = len(sets)
    A = np.zeros((geo.nw, n))
    for j, (cl, _) in enumerate(sets):
        A[cl, j] = 1
    covered = A.sum(1) > 0
    res = {'n_track_cols': len(d['cols']), 'distinct_E': len(seen), 'infeasible_at_I_by_my_oracle': nfe,
           'feasible_sets': n, 'all_words_covered_by_feasible_sets': bool(covered.all())}
    if covered.all():
        lp = linprog(np.ones(n), A_ub=-A, b_ub=-np.ones(geo.nw), bounds=(0, None), method='highs')
        res['lp_value'] = float(lp.fun)
        m = milp(np.ones(n), constraints=LinearConstraint(A, lb=np.ones(geo.nw), ub=np.inf),
                 integrality=np.ones(n), bounds=Bounds(0, 1), options={'time_limit': 300})
        x = np.round(m.x).astype(int) if m.x is not None else None
        if x is not None:
            chosen = [j for j in range(n) if x[j] == 1]
            cov = A[:, chosen].sum(1)
            res.update({'ilp_status': m.message, 'ilp_value': int(sum(x)), 'cover_sizes': sorted([len(sets[j][0]) for j in chosen], reverse=True),
                        'cover_covers_all': bool((cov >= 1).all()),
                        'cover_max_dist_from_I': max(sets[j][1] for j in chosen),
                        'cover_sets': [sets[j][0] for j in chosen]})
    res['time'] = round(time.time() - t0, 1)
    json.dump(res, open(outf, 'w'))
    print(json.dumps({k: v for k, v in res.items() if k != 'cover_sets'}))


if __name__ == '__main__':
    main()
