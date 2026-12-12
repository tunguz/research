#!/usr/bin/env python3
"""C3-stress: re-bound the 5 non-dead E57 orbits of claim C3 with a MORE
CONSERVATIVE POVM-feasibility oracle, on ALL 243 words (no subset sampling).

Track oracle: Clarabel feasibility of  I = sum c_l l l^dag + sum U_p X_p U_p^dag
(c >= 0, X_p >= 0); any non-'optimal' status counts as infeasible (risk: false
'infeasible' near the cone boundary -> W too small -> bound too large).
Here: minimise ||sum(...) - I||_F (always feasible, so the solver returns an
optimal value); a set counts as POVM-excludable if the distance is <= TOL
(default 1e-4) or if the solve fails.  This can only ENLARGE the family of
excludable sets, so W can only grow and the Farley bound sum(mu)/max(1,W)
can only drop.  If it still exceeds 8, the track's bound is not an artefact of
boundary false negatives.  Same column generation otherwise (pricing B&B from
attack/povm/survivors/cgx.py, imported unmodified).
Usage: robust_cg.py LIB I,J,K,L,M [--tol 1e-4] [--max-iter 60] [--tl 900]"""
import argparse
import json
import os
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))

from common import alice_from, Config, PC, maximal_masks, popcount   # noqa: E402
from cgx import max_weight_feasible_partial, closure_of               # noqa: E402


class RobustCone(PC.Cone):
    tol = 1e-4

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        import cvxpy as cp
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        if not idx:
            self.cache[E] = False
            return False
        span = [self.lines[g] for g in Ls] + [v for p in Ps for v in self.planes[p].T]
        # rank test with a loose tolerance (a rank-deficient generator set cannot reach I)
        if np.linalg.matrix_rank(np.array(span), tol=1e-6) < 3:
            self.cache[E] = False
            return False
        expr = 0
        if Ls:
            c = cp.Variable(len(Ls), nonneg=True)
            expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        for X, p in zip(Xs, Ps):
            U = self.planes[p]
            expr = expr + U @ X @ U.conj().T
        D = expr - np.eye(3)
        obj = cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2)
        prob = cp.Problem(cp.Minimize(obj), [X >> 0 for X in Xs])
        try:
            prob.solve(solver=cp.CLARABEL)
            if prob.status in ('optimal', 'optimal_inaccurate') and prob.value is not None:
                ok = prob.value <= self.tol
            else:
                ok = True            # conservative
        except Exception:
            ok = True
        self.cache[E] = ok
        return ok


def run(lib, idx, tol, max_iter, tl, node_limit, stop_lb=None):
    C = Config(alice_from(lib, idx))
    nb = len(C.words)
    cone = RobustCone(C, None)
    cone.tol = tol
    # single-word check with the robust oracle
    elig = [0] * nb
    for g, m in enumerate(cone.masks):
        x = m
        while x:
            low = x & -x
            elig[low.bit_length() - 1] |= 1 << g
            x ^= low
    bad = [w for w in range(nb) if elig[w] == 0 or not cone.feasible(elig[w])]
    cols = maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)])
    best = 0.0
    hist = []
    t0 = time.time()
    status = 'iter-cap'
    for it in range(max_iter):
        tstar, mu = PC.lp_dual(cols, nb)
        found, wbest, nodes, complete = max_weight_feasible_partial(C, mu, cone, 1.0, node_limit)
        smu = float(mu.sum())
        lb = smu / max(1.0, wbest) if complete else None
        if lb is not None:
            best = max(best, lb)
        hist.append([it, round(tstar, 6), round(smu, 6), round(wbest, 6), complete, nodes, lb])
        print(lib, idx, 'it', it, 'LP %.4f sum(mu) %.4f W %.4f complete %s LB %s best %.4f SDPs %d %.0fs'
              % (tstar, smu, wbest, complete, lb, best, len(cone.cache), time.time() - t0), flush=True)
        if stop_lb is not None and best > stop_lb:
            status = 'stopped-lb>%g' % stop_lb
            break
        if found is None:
            status = 'converged' if complete else 'node-limit'
            break
        T, E = found
        cols = maximal_masks(cols + [closure_of(E, cone, nb)])
        if time.time() - t0 > tl:
            status = 'time-limit'
            break
    return {'lib': lib, 'idx': list(idx), 'tol': tol, 'robust_unexcludable_words': len(bad),
            'best_lb': best, 'status': status, 'iters': len(hist), 'hist': hist[-6:],
            'sdps': len(cone.cache), 'time': time.time() - t0}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lib')
    ap.add_argument('idx')
    ap.add_argument('--tol', type=float, default=1e-4)
    ap.add_argument('--max-iter', type=int, default=60)
    ap.add_argument('--tl', type=float, default=900)
    ap.add_argument('--node-limit', type=int, default=400000)
    ap.add_argument('--stop-lb', type=float, default=None)
    ap.add_argument('--out', default=os.path.join(HERE, 'robust_cg.jsonl'))
    a = ap.parse_args()
    idx = tuple(int(t) for t in a.idx.split(','))
    rec = run(a.lib, idx, a.tol, a.max_iter, a.tl, a.node_limit, a.stop_lb)
    with open(a.out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print('RESULT', json.dumps(rec)[:600], flush=True)


if __name__ == '__main__':
    main()
