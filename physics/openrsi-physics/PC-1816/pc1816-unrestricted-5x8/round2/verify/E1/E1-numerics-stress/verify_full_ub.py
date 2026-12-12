"""Re-check the full-problem restricted LP of cg_full_ub.json (all 729 words,
G = I): solve the LP, and for every support column run the independent dual
oracle AND an explicit primal decomposition (residual, weight signs).  Saves
the support columns with LP weights (full_ub_support.json).  Numerical."""
import json
import time

import numpy as np
from scipy.optimize import linprog

import indep

if __name__ == '__main__':
    t0 = time.time()
    geo = indep.Geo(indep.alice_bases())
    nb = geo.nb
    d = json.load(open('cg_full_ub.json'))
    cols = [int(h, 16) for h in d['cols']]
    A = np.zeros((nb, len(cols)))
    for j, c in enumerate(cols):
        for i in indep.bits(c):
            A[i, j] = 1
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(nb), bounds=(0, None), method='highs')
    supp = [j for j in range(len(cols)) if res.x[j] > 1e-9]
    rec = []
    worst = 0.0
    nbad = 0
    for j in supp:
        c = cols[j]
        E = geo.E_of(c)
        v, val, info = geo.decide(E)
        pr = geo.primal(E)
        ok = (v is True) and pr.get('residual', 1) < 1e-6 and pr.get('min_x', 0) > -1e-8 and pr.get('min_eig_Y', 0) > -1e-8
        nbad += (not ok)
        worst = max(worst, pr.get('residual', 1))
        rec.append({'col': hex(c), 'size': c.bit_count(), 'lp_weight': float(res.x[j]), 'dual_verdict': str(v),
                    'dual_value': val, 'primal': pr, 'ok': bool(ok)})
    cover = A[:, supp] @ res.x[supp]
    out = {'lp_value': res.fun, 'n_cols': len(cols), 'support': len(supp), 'support_sizes': sorted(r['size'] for r in rec),
           'support_failed': nbad, 'worst_primal_residual': worst, 'min_coverage': float(cover.min()),
           'support_columns': rec, 'time_s': time.time() - t0}
    print(json.dumps({k: v for k, v in out.items() if k != 'support_columns'}), flush=True)
    json.dump(out, open('full_ub_support.json', 'w'), indent=1)
