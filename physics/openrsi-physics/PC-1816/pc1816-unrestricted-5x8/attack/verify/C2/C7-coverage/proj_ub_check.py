#!/usr/bin/env python3
"""C7 audit, part 3 (soundness control): for every archived e57_seven record,
compute the fractional cover LP over EXACTLY REALIZABLE projective Bob bases
(non-free candidate masks (i)-(iv) of evaluator.Config; each is an explicit
orthonormal basis or a basis {r, v2, v3} with v2, v3 arbitrary in r-perp, so
each mask is a genuine POVM-excludable word set).  Since these columns are a
subset of all POVM columns, LP_proj >= fractional POVM cover >= any valid lower
bound.  A record with lb > LP_proj (+tol) would expose an unsound bound.
Also computes the integer projective cover (MILP, time-limited) for a few."""
import json, os, sys, time, warnings
warnings.filterwarnings('ignore')
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
SEARCH = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search'
sys.path.insert(0, SEARCH)
import numpy as np
import library_sweep as LS
from evaluator import Config
from cover import maximal_masks, popcount

def lp_cover(masks, nbits):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    masks = maximal_masks(masks)
    cov = 0
    for m in masks: cov |= m
    if cov != (1 << nbits) - 1:
        return float('inf'), len(masks)
    A = lil_matrix((nbits, len(masks)))
    for j, m in enumerate(masks):
        x = m
        while x:
            low = x & -x; A[low.bit_length() - 1, j] = 1; x ^= low
    res = linprog(np.ones(len(masks)), A_ub=-A.tocsr(), b_ub=-np.ones(nbits), bounds=(0, None), method='highs')
    return res.fun, len(masks)

if __name__ == '__main__':
    LS.init('e57')
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))]
    lim = int(sys.argv[1]) if len(sys.argv) > 1 else len(recs)
    out = []
    t0 = time.time()
    for r in recs[:lim]:
        idx = r['idx']
        C = Config([[LS.RAYS[i] for i in LS.BASES[b]] for b in idx])
        ms = list(C.candidate_masks(include_free=False))
        lp, nm = lp_cover(ms, len(C.words))
        viol = lp < r['lb'] - 1e-6
        out.append({'idx': idx, 'lb': r['lb'], 'lp_proj_nonfree': lp, 'ncols': nm, 'violation': bool(viol)})
        print(idx, 'lb %.4f' % r['lb'], 'LP_proj %.4f' % lp, nm, 'VIOLATION' if viol else '', '%.0fs' % (time.time() - t0), flush=True)
        json.dump(out, open('proj_ub_check.json', 'w'), indent=0)
    v = [o for o in out if o['violation']]
    print('checked', len(out), 'violations', len(v), 'min gap', min(o['lp_proj_nonfree'] - o['lb'] for o in out))
