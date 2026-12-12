#!/usr/bin/env python3
"""C5 adversarial verification, part 2: reproduce a sample of the smallest
recorded bounds with the track's own procedures, but with an instrumented SDP
oracle that (a) records every solver status and (b) re-tests every
'infeasible' verdict with a strictly feasible reformulation
    d(E) = min || sum_g P_g - I ||_F ,  P_g PSD on generator g,
so that a false 'infeasible' (which would make W too small and the Farley
bound too large) shows up as d(E) ~ 0.  Single process.  Writes
v2_spot.jsonl in this folder only."""
import json
import os
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'survivors'))
sys.path.insert(0, SURV)

import common  # noqa: E402
from common import PC  # noqa: E402

STATS = {}


class AuditCone(PC.Cone):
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
        if np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            STATS['rank_reject'] = STATS.get('rank_reject', 0) + 1
            self.cache[E] = False
            return False

        def build():
            c = cp.Variable(len(Ls), nonneg=True) if Ls else None
            Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
            expr = 0
            if Ls:
                expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
            for X, p in zip(Xs, Ps):
                U = self.planes[p]
                expr = expr + U @ X @ U.conj().T
            return expr, Xs
        expr, Xs = build()
        prob = cp.Problem(cp.Minimize(0), [expr == self.G] + [X >> 0 for X in Xs])
        try:
            prob.solve(solver=cp.CLARABEL)
            st = prob.status
        except Exception as e:
            st = 'EXC:' + type(e).__name__
        ok = st in ('optimal', 'optimal_inaccurate')
        STATS['st:' + st] = STATS.get('st:' + st, 0) + 1
        if not ok:
            # strictly feasible reformulation: distance of G to the cone
            expr2, Xs2 = build()
            p2 = cp.Problem(cp.Minimize(cp.norm(expr2 - self.G, 'fro')), [X >> 0 for X in Xs2])
            try:
                p2.solve(solver=cp.CLARABEL)
                d = float(p2.value) if p2.value is not None else None
                st2 = p2.status
            except Exception as e:
                d, st2 = None, 'EXC:' + type(e).__name__
            STATS['dist_checks'] = STATS.get('dist_checks', 0) + 1
            if d is None:
                STATS['dist_fail'] = STATS.get('dist_fail', 0) + 1
            else:
                STATS['min_dist_infeasible'] = min(STATS.get('min_dist_infeasible', 9.9), d)
                if d < 1e-6:
                    STATS['FALSE_NEG_CANDIDATES'] = STATS.get('FALSE_NEG_CANDIDATES', 0) + 1
                    STATS.setdefault('fn_examples', []).append((len(Ls), len(Ps), d, st, st2))
                elif d < 1e-3:
                    STATS['near_boundary_1e-3'] = STATS.get('near_boundary_1e-3', 0) + 1
        self.cache[E] = ok
        return ok


PC.Cone = AuditCone   # every user of PC.Cone (fast_lb, cgx, hard_configs) now audits

SAMPLE = [
    ('fast', 'u12', [1, 3, 7, 19, 45, 57], 7.025),
    ('fast', 'gauss2', [0, 3, 9, 15, 17, 57], 7.11765),
    ('cg', 'real2', [2, 8, 9, 15, 18, 21], 7.14286),
    ('fast', 'u12', [1, 2, 7, 9, 23, 45], 7.03509),
    ('fast', 'gauss2', [0, 1, 9, 15, 23, 35], 7.13333),
    ('cg', 'real2', [1, 2, 4, 7, 8, 24], 7.05263),
    ('cg', 'u12', [1, 3, 7, 15, 23, 29], 7.25),
    ('fast', 'u12', [1, 3, 7, 15, 22, 23], 7.05263),
    ('fast', 'gauss2', [0, 3, 6, 15, 17, 27], 7.14286),
]


def main():
    import fast_lb
    from cgx import column_generation_x
    out = os.path.join(HERE, 'v2_spot.jsonl')
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(tuple(json.loads(l)['idx']))
    for kind, lib, idx, rec_lb in SAMPLE:
        if tuple(idx) in done:
            continue
        STATS.clear()
        t = time.time()
        if kind == 'fast':
            r = fast_lb.job((lib, tuple(idx), (150, 250, 400), 7.0, 400))
            lb = r.get('lb')
            extra = {'subset_tries': r.get('subset_tries'), 'method': r.get('method'), 'err': r.get('err')}
        else:
            res, cols, cone, C = column_generation_x(common.alice_from(lib, idx), node_limit=400_000,
                                                    time_limit=600, stop_lb=7.0)
            lb = res['lb']
            extra = {'status': res['status'], 'iters': res['iters'], 'hist': res['hist']}
        rec = {'kind': kind, 'lib': lib, 'idx': idx, 'recorded_lb': rec_lb, 'reproduced_lb': lb,
               'time': time.time() - t, 'oracle_stats': dict(STATS)}
        rec.update(extra)
        with open(out, 'a') as f:
            f.write(json.dumps(rec, default=str) + '\n')
        print(json.dumps(rec, default=str)[:800], flush=True)


if __name__ == '__main__':
    main()
