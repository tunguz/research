#!/usr/bin/env python3
"""For the six gauss2 orbits of claim C3: is the conservative projective LP
(fractional cover of the 243 words by the archived candidate masks, after
maximal-mask reduction, 0 <= x <= 1) exactly 12.5?  Masks come from the
archived float pipeline (evaluator.Config.candidate_masks, include_free=True);
HiGHS primal and dual solutions are rationalised and checked in exact
arithmetic:
  primal: x rational, 0 <= x <= 1, every word covered >= 1, sum x = value_p;
  dual:   y rational >= 0, every mask m has sum_{w in m} y_w <= 1, sum y = value_d
(the dual of the LP without upper bounds; a valid lower bound for the bounded
LP).  value_p == value_d == 25/2 proves LP = 12.5 exactly for that mask family.
Single process.  Writes exact_lp_six.json."""
import json
import os
import sys
from fractions import Fraction as Fr

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
SIX = [(1, 9, 23, 37, 39), (1, 39, 45, 63, 68), (3, 9, 17, 19, 23), (3, 9, 17, 19, 24),
       (3, 15, 35, 38, 62), (3, 15, 36, 37, 62)]


def main():
    import warnings
    warnings.filterwarnings('ignore')
    import numpy as np
    from scipy.optimize import linprog
    import library_sweep as LS
    from evaluator import Config
    from cover import maximal_masks
    LS.init('gauss2')
    out = []
    for idx in SIX:
        alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
        C = Config(alice)
        ms = maximal_masks(list(C.candidate_masks(include_free=True)))
        nw = len(C.words)
        n = len(ms)
        A = np.zeros((nw, n))
        for j, m in enumerate(ms):
            for w in range(nw):
                if (m >> w) & 1:
                    A[w, j] = 1
        rp = linprog(np.ones(n), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, 1), method='highs')
        rd = linprog(-np.ones(nw), A_ub=A.T, b_ub=np.ones(n), bounds=(0, None), method='highs')
        rec = {'idx': list(idx), 'n_masks_maximal': n, 'lp_primal_float': repr(rp.fun), 'lp_dual_float': repr(-rd.fun)}
        best = None
        for den in (2, 4, 6, 8, 12, 16, 24, 48, 96, 120, 240, 720, 5040):
            x = [Fr(round(t * den), den) for t in rp.x]
            y = [Fr(round(t * den), den) for t in rd.x]
            okp = all(0 <= t <= 1 for t in x) and all(
                sum(x[j] for j in range(n) if A[w, j]) >= 1 for w in range(nw))
            okd = all(t >= 0 for t in y) and all(
                sum(y[w] for w in range(nw) if A[w, j]) <= 1 for j in range(n))
            if okp and okd:
                best = (den, sum(x), sum(y))
                break
        if best:
            rec.update({'den': best[0], 'primal_exact': str(best[1]), 'dual_exact': str(best[2]),
                        'lp_exactly_12.5': best[1] == best[2] == Fr(25, 2)})
        else:
            rec.update({'den': None, 'lp_exactly_12.5': None})
        print(rec, flush=True)
        out.append(rec)
    json.dump(out, open(os.path.join(HERE, 'exact_lp_six.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
