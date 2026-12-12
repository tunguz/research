#!/usr/bin/env python3
"""Adversarial check of claim C1 (track C2), part 2: column generation for
the fractional POVM cover at G = I with an INDEPENDENT, more permissive cone
oracle, plus positive controls.

Oracle 'rescue': the track's Clarabel feasibility test first; whenever it
says 'infeasible', a second SDP (always feasible) minimises
t >= ||I - (sum c_q s_q s_q^dag + sum U_p X_p U_p^dag)||_F over c >= 0,
X_p >= 0; if t* <= TOL (or the solver fails) the set is declared FEASIBLE
and counted as a 'rescue' (a potential false negative of the track's test).
A permissive oracle can only enlarge the pricing maximum W, so the Farley
bound  sum(mu) / max(1, W)  computed with it is conservative.  The bound
uses sum(mu) (not the LP objective) and is recorded only for iterations
whose branch and bound completed.

Usage:
  robust_cg.py jobs.json --out X.jsonl [--stop-lb 7] [--tlim 300]
     jobs: list of ["e57", [idx...]] or ["real_analogue", null] or
     ["cabello", null]
"""
import argparse
import json
import os
import sys
import time
import warnings

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'survivors'))
sys.path.insert(0, SURV)

import numpy as np  # noqa: E402
from common import alice_from, Config, maximal_masks, PC  # noqa: E402
from cgx import max_weight_feasible_partial, closure_of  # noqa: E402

TOL = 1e-6


class RescueCone(PC.Cone):
    def __init__(self, C):
        super().__init__(C, None)
        self.rescues = 0
        self.fails = 0
        self.rescue_tmin = []

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        ok = PC.Cone.feasible(self, E)      # track's test (caches its verdict)
        if ok:
            return True
        import cvxpy as cp
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        if not idx:
            return False
        span = [self.lines[g] for g in Ls] + [v for p in Ps for v in self.planes[p].T]
        sv = np.linalg.svd(np.array(span), compute_uv=False)
        if len(sv) < 3 or sv[2] < 1e-6:      # generators do not span C^3: exact obstruction
            return False
        t = cp.Variable(nonneg=True)
        expr = 0
        if Ls:
            c = cp.Variable(len(Ls), nonneg=True)
            expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        for X, p in zip(Xs, Ps):
            U = self.planes[p]
            expr = expr + U @ X @ U.conj().T
        D = np.eye(3) - expr
        cons = [cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2) <= t] + [X >> 0 for X in Xs]
        prob = cp.Problem(cp.Minimize(t), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
            if prob.status in ('optimal', 'optimal_inaccurate'):
                tv = float(t.value)
                res = tv <= TOL
                if res:
                    self.rescue_tmin.append(tv)
            else:
                res = True
                self.fails += 1
        except Exception:
            res = True
            self.fails += 1
        if res:
            self.rescues += 1
        self.cache[E] = res
        return res


def alice_of(kind, idx):
    if kind == 'real_analogue':
        M = np.array([[1, 2, 2], [2, 1, -2], [2, -2, 1]], dtype=float) / 3
        A = [list(np.eye(3))]
        for s2 in (1, -1):
            for s3 in (1, -1):
                B = np.diag([1, s2, s3]) @ M
                A.append([B[:, k].astype(complex) for k in range(3)])
        return A
    if kind == 'cabello':
        w = np.exp(2j * np.pi / 3)
        F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]

        def flip(v, k):
            v = v.copy(); v[k] = -v[k]; return v
        return [list(np.eye(3)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    return alice_from(kind, idx)


def run(kind, idx, stop_lb, tlim, node_limit=400_000, max_iter=400, oracle='rescue'):
    C = Config(alice_of(kind, idx))
    nb = len(C.words)
    cols = maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)])
    cone = RescueCone(C) if oracle == 'rescue' else PC.Cone(C, None)
    t0 = time.time()
    best = 0.0
    hist = []
    status = 'iter-cap'
    for it in range(max_iter):
        tstar, mu = PC.lp_dual(cols, nb)
        smu = float(mu.sum())
        found, wbest, nodes, complete = max_weight_feasible_partial(C, mu, cone, 1.0, node_limit)
        if complete:
            best = max(best, smu / max(1.0, wbest))
        hist.append([it, round(tstar, 6), round(smu, 6), round(wbest, 6), complete, nodes])
        if stop_lb is not None and best > stop_lb + 1e-6:
            status = 'stopped-lb>%g' % stop_lb
            break
        if found is None:
            if complete:
                status = 'converged'
                best = max(best, smu)
            else:
                status = 'node-limit-no-column'
            break
        T, E = found
        cols = maximal_masks(cols + [closure_of(E, cone, nb)])
        if time.time() - t0 > tlim:
            status = 'time-limit'
            break
    rec = {'kind': kind, 'idx': idx, 'oracle': oracle, 'lb': best, 'lp_last': tstar, 'status': status,
           'iters': len(hist), 'sdps': len(cone.cache), 'time': round(time.time() - t0, 1), 'hist': hist[-4:]}
    if oracle == 'rescue':
        rec.update({'rescues': cone.rescues, 'solver_fails': cone.fails,
                    'rescue_t_max': max(cone.rescue_tmin) if cone.rescue_tmin else None})
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('jobs')
    ap.add_argument('--out', required=True)
    ap.add_argument('--stop-lb', type=float, default=7.0)
    ap.add_argument('--tlim', type=float, default=300)
    ap.add_argument('--oracle', default='rescue')
    args = ap.parse_args()
    jobs = json.load(open(args.jobs))
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            r = json.loads(l)
            done.add((r['kind'], tuple(r['idx']) if r['idx'] else None, r['oracle']))
    with open(args.out, 'a') as f:
        for kind, idx in jobs:
            key = (kind, tuple(idx) if idx else None, args.oracle)
            if key in done:
                continue
            stop = None if kind in ('real_analogue', 'cabello') else args.stop_lb
            try:
                rec = run(kind, idx, stop, args.tlim, oracle=args.oracle)
            except Exception as e:
                import traceback
                rec = {'kind': kind, 'idx': idx, 'oracle': args.oracle, 'err': traceback.format_exc()[-800:]}
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(json.dumps({k: rec.get(k) for k in ('kind', 'idx', 'lb', 'status', 'iters', 'sdps', 'time',
                                                         'rescues', 'solver_fails', 'err')}), flush=True)


if __name__ == '__main__':
    main()
