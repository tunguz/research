#!/usr/bin/env python3
"""C5 stress test, step 5 (small): the Farley bound in cgx/hard_configs is
computed as tstar / max(1, W) with tstar = restricted-LP optimum (res.fun),
while the valid quantity is sum(mu) / max(1, W(mu)).  This wraps
povm_check.lp_dual to record, at every LP solve, tstar - sum(mu) (mu = the
clipped HiGHS duals actually passed to the pricing) and the most negative raw
dual, during reruns of the two lowest early-stopped bounds."""
import json
import os
import sys
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
import common  # noqa
import povm_check as PC

LOG = []
_orig = PC.lp_dual


def lp_dual_logged(masks, nbits):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    from cover import maximal_masks
    ms = maximal_masks(masks)
    A = lil_matrix((nbits, len(ms)))
    for j, m in enumerate(ms):
        x = m
        while x:
            low = x & -x
            A[low.bit_length() - 1, j] = 1
            x ^= low
    res = linprog(np.ones(len(ms)), A_ub=-A.tocsr(), b_ub=-np.ones(nbits), bounds=(0, None), method='highs')
    raw = -res.ineqlin.marginals
    mu = np.maximum(raw, 0)
    LOG.append({'tstar': float(res.fun), 'sum_mu': float(mu.sum()), 'diff': float(res.fun - mu.sum()),
                'min_raw': float(raw.min()),
                'max_col_weight': float(max(sum(mu[b] for b in range(nbits) if (m >> b) & 1) for m in ms))})
    return res.fun, mu


PC.lp_dual = lp_dual_logged

if __name__ == '__main__':
    import fast_lb
    out = {}
    for lib, idx in (('u12', (1, 3, 7, 19, 45, 57)), ('gauss2', (0, 3, 9, 15, 17, 30))):
        LOG.clear()
        r = fast_lb.job((lib, idx, (150, 250, 400), 7.0, 300))
        out['%s %s' % (lib, list(idx))] = {'lb': r.get('lb'), 'n_lp': len(LOG),
                                           'max_abs_diff_tstar_minus_summu': max(abs(x['diff']) for x in LOG),
                                           'max_diff_tstar_minus_summu': max(x['diff'] for x in LOG),
                                           'min_raw_dual': min(x['min_raw'] for x in LOG),
                                           'max_restricted_column_weight': max(x['max_col_weight'] for x in LOG)}
        print(lib, idx, out['%s %s' % (lib, list(idx))], flush=True)
    json.dump(out, open(os.path.join(HERE, 'lp_dual_check.json'), 'w'), indent=1)
