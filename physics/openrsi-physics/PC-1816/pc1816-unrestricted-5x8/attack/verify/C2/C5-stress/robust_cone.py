"""Instrumented / generous replacement for search/povm_check.Cone (C5 stress test).

Same generators (special lines + Alice planes a-perp), same rank test.  For
every generator set E that passes the rank test it solves
  (a) the track's primal feasibility SDP  (sum c_l l l* + sum U X U* = I),
      recording the CVXPY status or the exception (the track maps exceptions
      to 'infeasible');
  (b) an independent, always strictly feasible distance problem
      d(E) = min || I - M ||_F  over M in the cone of E
      (Clarabel; SCS fallback).  The cone is a finite sum of PSD subcones,
      hence closed, so I is in the cone iff d(E) = 0.
Verdict used by the search = (a) says feasible OR d(E) < GEN_TOL.  This can
only enlarge the set of POVM-excludable word sets, i.e. W can only grow and
the Farley bound sum(mu)/W can only shrink: a bound obtained with this cone
is at least as conservative as the track's.  Every call is logged so that the
infeasibility margins (d of every 'infeasible' verdict) can be inspected.
"""
import os
import sys

import numpy as np

SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
import common  # noqa: E402,F401  (adds search/ to sys.path)
import povm_check as PC  # noqa: E402

GEN_TOL = 1e-4
MODE = 'generous'     # or 'orig' (verdicts of the track's SDP, distances only logged)
INSTANCES = []
_ORIG = PC.Cone


class RobustCone(_ORIG):
    def __init__(self, C, G=None, anyG=False):
        super().__init__(C, G, anyG)
        self.log = {}          # E -> (orig_status, dist, verdict)
        INSTANCES.append(self)

    def _gens(self, E):
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        return idx, Ls, Ps

    def _expr(self, cp, Ls, Ps):
        c = cp.Variable(len(Ls), nonneg=True) if Ls else None
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        expr = 0
        if Ls:
            expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
        for X, p in zip(Xs, Ps):
            U = self.planes[p]
            expr = expr + U @ X @ U.conj().T
        return expr, Xs

    def _orig_status(self, Ls, Ps):
        import cvxpy as cp
        expr, Xs = self._expr(cp, Ls, Ps)
        prob = cp.Problem(cp.Minimize(0), [expr == self.G] + [X >> 0 for X in Xs])
        try:
            prob.solve(solver=cp.CLARABEL)
            return str(prob.status)
        except Exception as e:
            return 'EXC:' + type(e).__name__

    def _dist(self, Ls, Ps):
        import cvxpy as cp
        expr, Xs = self._expr(cp, Ls, Ps)
        t = cp.Variable()
        cons = [cp.norm(self.G - expr, 'fro') <= t] + [X >> 0 for X in Xs]
        prob = cp.Problem(cp.Minimize(t), cons)
        for solver, kw in ((cp.CLARABEL, {}), (cp.SCS, {'eps': 1e-9, 'max_iters': 200000})):
            try:
                prob.solve(solver=solver, **kw)
                if prob.status in ('optimal', 'optimal_inaccurate') and t.value is not None:
                    return float(max(t.value, 0.0)), solver
            except Exception:
                continue
        return None, None

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        idx, Ls, Ps = self._gens(E)
        if not idx:
            self.cache[E] = False
            self.log[E] = ('empty', None, False)
            return False
        span = [self.lines[g] for g in Ls] + [v for p in Ps for v in self.planes[p].T]
        if np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            # record the smallest singular value, to check the rank test is not borderline
            sv = np.linalg.svd(np.array(span), compute_uv=False)
            s3 = float(sv[2]) if len(sv) >= 3 else 0.0
            self.cache[E] = False
            self.log[E] = ('rank<3', s3, False)
            return False
        s0 = self._orig_status(Ls, Ps)
        d, solver = self._dist(Ls, Ps)
        ok0 = s0 in ('optimal', 'optimal_inaccurate')
        if MODE == 'orig':
            verdict = ok0          # logging only: reproduce the track's verdicts exactly
        else:
            verdict = ok0 or (d is not None and d < GEN_TOL) or d is None
        self.cache[E] = verdict
        self.log[E] = (s0, d, verdict)
        return verdict


def install():
    PC.Cone = RobustCone


def stats(instances):
    from collections import Counter
    st = Counter()
    min_d_infeas = None
    max_d_feas = None
    flagged = []
    rank_min_sv = None
    for cone in instances:
        for E, (s0, d, v) in cone.log.items():
            st[s0] += 1
            if s0 == 'rank<3':
                rank_min_sv = d if rank_min_sv is None else max(rank_min_sv, d)   # largest 3rd sv among rank-deficient
                continue
            if s0 == 'empty':
                continue
            ok0 = s0 in ('optimal', 'optimal_inaccurate')
            if d is None:
                flagged.append(('no-distance', s0))
                continue
            if v and not ok0:
                flagged.append(('orig-infeasible-but-d<GEN_TOL', s0, d))
            if ok0 and d > 1e-5:
                flagged.append(('orig-feasible-but-d>1e-5', s0, d))
            if not v:
                min_d_infeas = d if min_d_infeas is None else min(min_d_infeas, d)
            if ok0:
                max_d_feas = d if max_d_feas is None else max(max_d_feas, d)
    return {'status_counts': dict(st), 'min_dist_among_infeasible': min_d_infeas,
            'max_dist_among_orig_feasible': max_d_feas, 'largest_3rd_sv_among_rank_deficient': rank_min_sv,
            'n_flagged': len(flagged), 'flagged_examples': flagged[:10]}
