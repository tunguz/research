#!/usr/bin/env python3
"""ILP cross-check of CAP (independent algorithm from the word-first DP).
Variables x_w (word chosen), y_g (generator g in E(U)).  y_g + x_w <= 1 if g not in elig(w);
for every separator mask k: sum_{g not in mask_k} y_g >= 1  (U unseparated).  max sum wt x.
Then the ILP optimum set is re-checked exactly with integer bit operations, and the
ILP is re-solved with the constraint sum wt x >= CAP+1 to confirm infeasibility (numerical).
Usage: python ilp_cap.py MASKS.json"""
import json
import sys

import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix


def main():
    d = json.load(open(sys.argv[1]))
    masks = [int(x) for x in d['masks']]
    elig = [int(x) for x in d['elig']]
    wt = d['wt']
    ng = d['ng']
    nw = len(wt)
    full = (1 << ng) - 1
    nv = nw + ng
    rows = []
    lo = []
    hi = []
    for g in range(ng):
        for w in range(nw):
            if not (elig[w] >> g) & 1:
                rows.append({w: 1, nw + g: 1})
                lo.append(-np.inf)
                hi.append(1)
    for mk in masks:
        comp = full & ~mk
        r = {nw + g: 1 for g in range(ng) if (comp >> g) & 1}
        rows.append(r)
        lo.append(1)
        hi.append(np.inf)
    A = lil_matrix((len(rows), nv))
    for i, r in enumerate(rows):
        for j, v in r.items():
            A[i, j] = v
    c = np.zeros(nv)
    c[:nw] = -np.array(wt, dtype=float)
    res = milp(c, constraints=[LinearConstraint(A.tocsr(), lo, hi)], integrality=np.ones(nv),
               bounds=Bounds(0, 1), options={'disp': False, 'time_limit': 600})
    out = {'status': int(res.status), 'message': res.message}
    if res.x is not None:
        U = [w for w in range(nw) if res.x[w] > 0.5]
        E = full
        for w in U:
            E &= elig[w]
        unsep = all(E & ~mk != 0 for mk in masks)
        out.update({'ilp_opt_weight': int(sum(wt[w] for w in U)), 'opt_set': U, 'opt_set_unseparated_exact': unsep,
                    'ilp_obj': float(-res.fun), 'mip_dual_bound': float(-getattr(res, 'mip_dual_bound', np.nan))})
        cap = int(sum(wt[w] for w in U))
        # infeasibility of weight >= cap + 1
        A2 = lil_matrix((1, nv))
        for w in range(nw):
            A2[0, w] = wt[w]
        res2 = milp(np.zeros(nv), constraints=[LinearConstraint(A.tocsr(), lo, hi),
                                                LinearConstraint(A2.tocsr(), cap + 1, np.inf)],
                    integrality=np.ones(nv), bounds=Bounds(0, 1), options={'disp': False, 'time_limit': 600})
        out['weight_ge_cap_plus_1'] = {'status': int(res2.status), 'message': res2.message}
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
