#!/usr/bin/env python3
"""Robustness of track N's Farley bound at G = I for a seven-basis E57 orbit
(verifier N6-logic, NUMERICAL).

1. Replays seven_I3_covers.job (same code path: fastcg.FastCone at G = I,
   lp_dual_ipm, price_deadline, multi-column closure) while recording the
   Clarabel status of EVERY cone test (FastCone treats any status other than
   Solved/AlmostSolved as 'infeasible', so MaxIterations / NumericalError /
   InsufficientProgress on a feasible set would silently shrink U).
2. Takes the weights mu of the iteration that gave the best Farley bound and
   recomputes U = max mu(T) over cone-feasible word sets with a CONSERVATIVE
   oracle: E is declared feasible if the infinity-norm distance (hvec
   coordinates) from I to cone(E) is <= TOL_DIST (default 1e-6), or if the
   distance solve itself does not return Solved/AlmostSolved.  This
   over-approximates feasibility, so sum(mu)/max(1, U_cons) is a bound that
   does not rely on Clarabel deciding boundary cases correctly.
Output: robust_U_<idx>.json in this folder.
Usage: python robust_U_check.py idx(comma) [replay_seconds] [tol_dist]
"""
import collections
import json
import os
import sys
import time
import types

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ANY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
sys.path.insert(0, ANY)

import numpy as np  # noqa: E402
import scipy.sparse as sp  # noqa: E402
import clarabel  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
from cover import maximal_masks  # noqa: E402

STATUS = collections.Counter()


class _RecSolver:
    def __init__(self, *a, **k):
        self._s = clarabel.DefaultSolver(*a, **k)

    def solve(self):
        sol = self._s.solve()
        STATUS[str(sol.status).split('.')[-1]] += 1
        return sol


proxy = types.SimpleNamespace(**{k: getattr(clarabel, k) for k in dir(clarabel) if not k.startswith('__')})
proxy.DefaultSolver = _RecSolver
FG.clarabel = proxy


class ConsCone(FG.FastCone):
    """Conservative feasibility at G = I: dist_inf(I, cone(E)) <= tol, or unclear status."""
    tol = 1e-6
    unclear = 0
    near = 0

    def _solve(self, Ls, Ps):
        nL, nP = len(Ls), len(Ps)
        nvar = nL + 4 * nP + 9 + 1
        d0, t0 = nL + 4 * nP, nL + 4 * nP + 9
        rows, cols, vals, b = [], [], [], []
        for q, g in enumerate(Ls):
            for i in range(9):
                if self.Lvec[g][i] != 0:
                    rows.append(i); cols.append(q); vals.append(self.Lvec[g][i])
        for q, p in enumerate(Ps):
            Bm = self.Pmat[p]
            for i in range(9):
                for j in range(4):
                    if Bm[i, j] != 0:
                        rows.append(i); cols.append(nL + 4 * q + j); vals.append(Bm[i, j])
        for i in range(9):
            rows.append(i); cols.append(d0 + i); vals.append(-1.0)
        b.extend(list(core.hvec(self.Gfix)))
        r = 9
        cones = [clarabel.ZeroConeT(9)]
        nn = 0
        for i in range(9):
            rows += [r + nn, r + nn]; cols += [d0 + i, t0]; vals += [1.0, -1.0]; b.append(0.0); nn += 1
            rows += [r + nn, r + nn]; cols += [d0 + i, t0]; vals += [-1.0, -1.0]; b.append(0.0); nn += 1
        for q in range(nL):
            rows.append(r + nn); cols.append(q); vals.append(-1.0); b.append(0.0); nn += 1
        cones.append(clarabel.NonnegativeConeT(nn))
        r += nn
        for q in range(nP):
            for j in range(4):
                rows.append(r + j); cols.append(nL + 4 * q + j); vals.append(-1.0); b.append(0.0)
            r += 4
            cones.append(clarabel.SecondOrderConeT(4))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        qv = np.zeros(nvar)
        qv[t0] = 1.0
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.max_iter = 200
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), qv, A, np.array(b), cones, st).solve()
        self.nsolve += 1
        status = str(sol.status).split('.')[-1]
        if status not in ('Solved', 'AlmostSolved'):
            ConsCone.unclear += 1
            return True
        tval = float(np.array(sol.x)[t0])
        if tval <= self.tol:
            return True
        if tval <= 1e-4:
            ConsCone.near += 1
        return False


def main():
    idx = [int(t) for t in sys.argv[1].split(',')]
    secs = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    if len(sys.argv) > 3:
        ConsCone.tol = float(sys.argv[3])
    tag = '-'.join(map(str, idx))
    C = PC.Config(core.alice_from('e57', idx))
    nb = len(C.words)
    cone = FG.FastCone(C, G=np.eye(3))
    cols = maximal_masks([1 << i for i in range(nb)] + list(C.candidate_masks(include_free=False)))
    t0 = time.time()
    best_lb, it, hist, best_mu, best_U = 0.0, 0, [], None, None
    while time.time() - t0 < secs:
        val, mu = FG.lp_dual_ipm(cols, nb)
        coll = []
        best, bestT, U, nodes, exact = FG.price_deadline(C, mu, cone, 10 ** 9, deadline=min(t0 + secs, time.time() + 60),
                                                         collect=coll)
        lb = float(mu.sum() / max(1.0, U))
        hist.append({'iter': it, 'lp': float(val), 'best': float(best), 'U': float(U), 'exact': bool(exact), 'lb': lb})
        if lb > best_lb:
            best_lb, best_mu, best_U = lb, mu.copy(), float(U)
        it += 1
        if exact and best <= 1 + 1e-7:
            break
        if best_lb > 6 + 0.05 and it > 3:
            break
        if bestT is None or best <= 1 + 1e-7:
            continue
        new = [FG.closure(cone, nb, bestT[1])] + [FG.closure(cone, nb, E) for _, E in sorted(coll, key=lambda t: -t[0])[:30]]
        cols = maximal_masks(cols + new)
    replay = {'best_lb': best_lb, 'U_at_best': best_U, 'sum_mu_at_best': float(best_mu.sum()), 'iters': it,
              'hist': hist, 'clarabel_status_counts_fastcone': dict(STATUS), 'time': round(time.time() - t0, 1)}
    print('replay', json.dumps({k: v for k, v in replay.items() if k != 'hist'}), flush=True)
    STATUS.clear()
    cc = ConsCone(C, G=np.eye(3))
    t1 = time.time()
    bestc, bestTc, Uc, nodesc, exactc = FG.price_deadline(C, best_mu, cc, 10 ** 9, deadline=time.time() + 900)
    cons = {'tol_dist': ConsCone.tol, 'U_conservative': float(Uc), 'best_conservative': float(bestc), 'exact': bool(exactc),
            'nodes': nodesc, 'nsolve': cc.nsolve, 'unclear_status_counted_feasible': ConsCone.unclear,
            'near_boundary_1e-4': ConsCone.near, 'farley_lb_conservative': float(best_mu.sum() / max(1.0, Uc)),
            'time': round(time.time() - t1, 1)}
    print('conservative', json.dumps(cons), flush=True)
    json.dump({'lib': 'e57', 'idx': idx, 'replay': replay, 'conservative': cons, 'label': 'numerical'},
              open(os.path.join(HERE, 'robust_U_%s.json' % tag), 'w'), indent=1)


if __name__ == '__main__':
    main()
