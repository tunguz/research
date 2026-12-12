#!/usr/bin/env python3
"""CEGAR controls for claim C4 on the 5 Cabello-type orbits (single process).

* Positive control: k = 8 projective + 1 POVM MUST be feasible (a 9-basis
  projective cover exists, so 8 of its bases plus the 9th used as a POVM work).
  A spurious (wrongly 'unexcludable') core could make CEGAR say 'infeasible'.
  A found solution is re-checked with an independent primal SDP (own code).
* Robustness: k = 6 with CONSERVATIVE projective masks (every free triple
  counted, no numerical realizability filter).  Every newly learned core is
  re-certified with the independent dual certificate of verify_c4.Geo.
Uses the track's own Completion class (imported, unmodified).  Output:
cegar_controls.json in this folder.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, HERE)
from verify_c4 import Geo, alice_of     # noqa: E402
sys.path.insert(0, SURV)
from completion import Completion       # noqa: E402

OUT = os.path.join(HERE, 'cegar_controls.json')
ORBITS = [[0, 1, 10, 13, 18, 21], [1, 4, 11, 14, 16, 19], [1, 4, 10, 13, 18, 21],
          [0, 10, 11, 13, 18, 21], [0, 10, 11, 12, 16, 19]]


def primal_feasible(G, T):
    """Independent primal test: I = sum c_l l l^+ + sum U X U^+ ; residual check."""
    import cvxpy as cp
    L, P = G.eligible(T)
    c = cp.Variable(len(L), nonneg=True) if L else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in P]
    expr = 0
    for q, li in enumerate(L):
        l = G.lines[li]
        expr = expr + c[q] * np.outer(l, l.conj())
    for X, pc in zip(Xs, P):
        U = G.U[pc]
        expr = expr + U @ X @ U.conj().T
    if not L and not P:
        return {'feasible': False, 'why': 'no eligible generator'}
    prob = cp.Problem(cp.Minimize(0), [expr == np.eye(3)] + [X >> 0 for X in Xs])
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return {'feasible': False, 'status': prob.status}
    M = np.zeros((3, 3), complex)
    minc = 0.0
    if L:
        cv = np.maximum(c.value, 0)
        minc = float(c.value.min())
        for q, li in enumerate(L):
            M += cv[q] * np.outer(G.lines[li], G.lines[li].conj())
    mineig = 0.0
    for X, pc in zip(Xs, P):
        Xv = (X.value + X.value.conj().T) / 2
        w, V = np.linalg.eigh(Xv)
        mineig = min(mineig, float(w.min()))
        Xv = V @ np.diag(np.maximum(w, 0)) @ V.conj().T
        M += G.U[pc] @ Xv @ G.U[pc].conj().T
    return {'feasible': True, 'status': prob.status, 'residual_after_clipping': float(np.abs(M - np.eye(3)).max()),
            'min_c': minc, 'min_eig_X': mineig}


def main():
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    t0 = time.time()
    for idx in ORBITS:
        key = '-'.join(map(str, idx))
        if key in res and res[key].get('done'):
            continue
        alice = alice_of(idx)
        G = Geo(alice)
        Co = Completion(alice, realizable=False)
        d = {'idx': idx, 'n_maximal_conservative_masks': len(Co.masks)}
        # positive control k = 8
        r8 = Co.cegar(8, time_limit=400)
        d['k8'] = {k: r8[k] for k in ('status', 'iters', 'ncores', 'core_sizes', 'time')}
        if r8['solution'] is not None:
            S = r8['solution']['survivors']
            ch = r8['solution']['chosen']
            d['k8']['n_survivors'] = len(S)
            d['k8']['chosen_kinds'] = [Co.ms[Co.masks[j]][0] for j in ch]
            d['k8']['independent_primal'] = primal_feasible(G, S)
            # realizability of free masks used
            from evaluator import free_basis
            d['k8']['free_realizable'] = [free_basis(*Co.ms[Co.masks[j]][1]) is not None
                                          for j in ch if Co.ms[Co.masks[j]][0] == 'v']
        print(key, 'k8', d['k8'], '%.0fs' % (time.time() - t0), flush=True)
        # robustness k = 6, conservative masks
        r6 = Co.cegar(6, time_limit=900)
        d['k6_conservative'] = {k: r6[k] for k in ('status', 'iters', 'ncores', 'core_sizes', 'time')}
        bad = []
        for core in r6['cores']:
            cc = G.dual_cert(core)
            if not cc['ok']:
                bad.append([core, cc])
        d['k6_conservative']['cores_certified'] = len(r6['cores']) - len(bad)
        d['k6_conservative']['cores_not_certified'] = bad[:5]
        if r6['solution'] is not None:
            d['k6_conservative']['solution_survivors'] = r6['solution']['survivors']
            d['k6_conservative']['solution_kinds'] = [Co.ms[Co.masks[j]][0] for j in r6['solution']['chosen']]
        d['done'] = True
        res[key] = d
        json.dump(res, open(OUT, 'w'), indent=1)
        print(key, 'k6cons', d['k6_conservative']['status'], d['k6_conservative']['ncores'],
              d['k6_conservative']['core_sizes'], 'certified', d['k6_conservative']['cores_certified'],
              '%.0fs' % (time.time() - t0), flush=True)
    print('done %.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
