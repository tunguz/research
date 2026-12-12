#!/usr/bin/env python3
"""Column generation over all Bob POVMs at a fixed G, or ROBUSTLY over a
convex outer approximation of W, with Farley lower bounds (track N, step 3).

Cone C(T) as in search/povm_check.Cone (special lines hitting every word of
T, planes a^perp of Alice rays contained in every word of T).  Feasibility
G in C(T) is tested by an SOCP solved with Clarabel directly (nonnegative
line coefficients, 2x2 Hermitian PSD plane blocks as 4-dim second-order
cones).

Modes
  fixed G : feasible(E) <=> G in cone(E).
  robust  : feasible(E) <=> exists G with tr G = 1, G in cone(E), G in R,
            where R is an outer approximation of W: the Gell-Mann box
            {s_k^- <= tr(lambda_k G) <= s_k^+} from the support functions
            (optionally intersected with the exact W constraints of a word
            subset).  Every column feasible at some G in W is feasible here,
            so the robust fractional cover is a lower bound on the fractional
            cover at EVERY G in W (and the Farley bound sum(mu)/max(1,U) of any
            iteration is a valid lower bound for all G in W simultaneously).
NUMERICAL (HiGHS LP, Clarabel SOCP).
"""
import json
import os
import sys
import time
import warnings

import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
sys.path.insert(0, os.path.join(ROOT, 'attack/povm/families'))
warnings.filterwarnings('ignore')

import clarabel  # noqa: E402
import core  # noqa: E402
import povm_check as PC  # noqa: E402
from cover import maximal_masks, popcount, milp_min_cover  # noqa: E402
from cg_farley import price_best_first  # noqa: E402


class FastCone(PC.Cone):
    def __init__(self, C, G=None, box=None, wgeo=None, wwords=None):
        super().__init__(C, None)
        self.Gfix = None if G is None else np.asarray(G, dtype=complex)
        if self.Gfix is not None:
            self.Gfix = 3 * self.Gfix / np.trace(self.Gfix).real
        self.box = box            # list of (D, lo, hi) with lo <= tr(D G) <= hi
        self.wgeo = wgeo
        self.wwords = wwords or []
        self.cuts = []            # robust mode: 9-vectors c with c . vec(G) >= 0 (valid on W)
        self.Lvec = [core.line_vec(v) for v in self.lines]
        self.Pmat = [core.block_matrix(U) for U in self.planes]
        self.nsolve = 0

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        if not idx:
            self.cache[E] = False
            return False
        span = [self.lines[g] for g in Ls] + [v for p in Ps for v in self.planes[p].T]
        if np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            self.cache[E] = False
            return False
        ok = self._solve(Ls, Ps)
        self.cache[E] = ok
        return ok

    def solve_G(self, E):
        """Robust mode: a G (tr G = 1, in the outer approximation) with G in cone(E), or None."""
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        self._want_G = True
        ok = self._solve(Ls, Ps)
        self._want_G = False
        return self._last_G if ok else None

    def _solve(self, Ls, Ps):
        nL, nP = len(Ls), len(Ps)
        robust = self.Gfix is None
        ng = 9 if robust else 0
        m = self.C.m
        nwv = 4 * m * len(self.wwords) if robust else 0
        nvar = nL + 4 * nP + ng + nwv
        rows, cols, vals, b = [], [], [], []
        cones = []
        r = 0
        # equality: sum c L + sum B y - g = 0   (or = vec(G))
        for q, g in enumerate(Ls):
            for i in range(9):
                if self.Lvec[g][i] != 0:
                    rows.append(r + i); cols.append(q); vals.append(self.Lvec[g][i])
        for q, p in enumerate(Ps):
            Bm = self.Pmat[p]
            c0 = nL + 4 * q
            for i in range(9):
                for j in range(4):
                    if Bm[i, j] != 0:
                        rows.append(r + i); cols.append(c0 + j); vals.append(Bm[i, j])
        g0 = nL + 4 * nP
        if robust:
            for i in range(9):
                rows.append(r + i); cols.append(g0 + i); vals.append(-1.0)
            b.extend([0.0] * 9)
        else:
            b.extend(list(core.hvec(self.Gfix)))
        r += 9
        nzero = 9
        if robust:
            # tr G = 1
            for i in range(3):
                rows.append(r); cols.append(g0 + i); vals.append(1.0)
            b.append(1.0)
            r += 1
            nzero += 1
            # exact W constraints for a word subset
            for qi, wi in enumerate(self.wwords):
                w = self.wgeo.words[wi]
                for x in range(m):
                    Bm = self.wgeo.B[(x, w[x])]
                    c0 = g0 + 9 + 4 * (qi * m + x)
                    for i in range(9):
                        for j in range(4):
                            if Bm[i, j] != 0:
                                rows.append(r + i); cols.append(c0 + j); vals.append(Bm[i, j])
                for i in range(9):
                    rows.append(r + i); cols.append(g0 + i); vals.append(-1.0)
                b.extend([0.0] * 9)
                r += 9
                nzero += 9
        cones.append(clarabel.ZeroConeT(nzero))
        # nonnegative: line coefficients, box
        nn = 0
        for q in range(nL):
            rows.append(r + nn); cols.append(q); vals.append(-1.0); b.append(0.0); nn += 1
        if robust:
            for cvec in self.cuts:
                for i in range(9):
                    if cvec[i] != 0:
                        rows.append(r + nn); cols.append(g0 + i); vals.append(-cvec[i])
                b.append(1e-8); nn += 1          # c . g >= -1e-8 (slack for solver tolerance)
        if robust and self.box:
            for D, lo, hi in self.box:
                dv = core.DW * core.hvec(D)
                for i in range(9):
                    if dv[i] != 0:
                        rows.append(r + nn); cols.append(g0 + i); vals.append(dv[i])
                b.append(hi); nn += 1
                for i in range(9):
                    if dv[i] != 0:
                        rows.append(r + nn); cols.append(g0 + i); vals.append(-dv[i])
                b.append(-lo); nn += 1
        if nn:
            cones.append(clarabel.NonnegativeConeT(nn))
            r += nn
        # SOC blocks
        for q in range(nP):
            c0 = nL + 4 * q
            for j in range(4):
                rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
            r += 4
            cones.append(clarabel.SecondOrderConeT(4))
        if robust:
            for qi in range(len(self.wwords)):
                for x in range(m):
                    c0 = g0 + 9 + 4 * (qi * m + x)
                    for j in range(4):
                        rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
                    r += 4
                    cones.append(clarabel.SecondOrderConeT(4))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.max_iter = 100
        solver = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st)
        sol = solver.solve()
        self.nsolve += 1
        status = str(sol.status).split('.')[-1]
        if getattr(self, '_want_G', False) and robust and status in ('Solved', 'AlmostSolved'):
            x = np.array(sol.x)
            self._last_G = core.hmat(x[g0:g0 + 9])
        return status in ('Solved', 'AlmostSolved')


def price_deadline(C, mu, cone, node_budget, deadline=None, collect=None):
    """Best-first branch and bound for max mu(T) over cone-feasible word sets
    (copy of attack/povm/families/cg_farley.price_best_first with a wall-clock
    deadline).  Returns (best, bestT, U, nodes, exact); U >= max mu(T) always."""
    import heapq
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    elig = {}
    for w in words:
        e = 0
        for g, mk in enumerate(cone.masks):
            if (mk >> w) & 1:
                e |= 1 << g
        elig[w] = e
    allE = (1 << len(cone.masks)) - 1
    best, bestT = 0.0, None
    heap = [(-float(sum(mu[w] for w in words)), 0.0, 0, (), allE)]
    nodes = 0
    while heap:
        negb, wT, pos, T, E = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, bestT, best, nodes, True
        nodes += 1
        if nodes > node_budget or (deadline is not None and time.time() > deadline):
            return best, bestT, max(best, b), nodes, False
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not cone.feasible(E2):
                continue
            wT2 = wT + mu[w]
            T2 = T + (w,)
            if collect is not None and wT2 > 1 + 1e-7:
                collect.append((wT2, E2))
            if wT2 > best:
                best, bestT = wT2, (T2, E2)
            rest = 0.0
            for w2 in words[q + 1:]:
                if E2 & elig[w2]:
                    rest += mu[w2]
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                heapq.heappush(heap, (-b2, wT2, q + 1, T2, E2))
    return best, bestT, best, nodes, True


def closure(cone, nb, E):
    clo = (1 << nb) - 1
    for g in range(len(cone.masks)):
        if (E >> g) & 1:
            clo &= cone.masks[g]
    return clo


def col_elig(cone, mask):
    """Generators eligible for every word of the column mask."""
    E = (1 << len(cone.masks)) - 1
    for g, mk in enumerate(cone.masks):
        if (mask & mk) != mask:
            E &= ~(1 << g)
    return E


def run_cg(C, cone, node_budget=20000, max_iter=200, seconds=600, init_cols=None, stop_lb=None, log=None,
           seed_proj=False, mu0=None, filter_seeds=False):
    """Column generation with best-first pricing; returns dict with best Farley LB.
    mu0: weights for the first pricing round (any nonnegative weights give a
    valid Farley bound).  filter_seeds: keep only init_cols feasible at the cone."""
    nb = len(C.words)
    seeds = list(init_cols or [])
    if seed_proj:
        seeds += list(C.candidate_masks(include_free=False))
    nseed0 = len(seeds)
    if filter_seeds:
        seeds = [c for c in seeds if cone.feasible(col_elig(cone, c))]
    cols = maximal_masks([1 << i for i in range(nb)] + seeds)
    best_lb = 0.0
    t0 = time.time()
    hist = []
    val = None
    complete = False
    for it in range(max_iter):
        val, mu = PC.lp_dual(cols, nb)
        use_mu = mu0 if (it == 0 and mu0 is not None) else mu
        best, bestT, U, nodes, exact = price_deadline(C, use_mu, cone, node_budget, deadline=t0 + seconds)
        lb = float(use_mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'lp': float(val), 'price_best': float(best), 'U': float(U), 'exact': exact,
               'lb': lb, 'best_lb': best_lb, 'nodes': nodes, 'nsolve': cone.nsolve, 't': round(time.time() - t0, 1),
               'mu0': bool(use_mu is mu0)}
        hist.append(rec)
        if log:
            print(json.dumps(rec), file=log, flush=True)
        if use_mu is mu and exact and best <= 1 + 1e-7:
            complete = True
            best_lb = max(best_lb, float(val))
            break
        if stop_lb is not None and best_lb > stop_lb + 1e-6:
            break
        if bestT is not None and best > 1 + 1e-7:
            cols = maximal_masks(cols + [closure(cone, nb, bestT[1])])
        elif use_mu is mu:
            break
        if time.time() - t0 > seconds:
            break
    return {'lp_restricted': None if val is None else float(val), 'complete': complete, 'best_lb': best_lb,
            'iters': len(hist), 'nsolve': cone.nsolve, 'time': round(time.time() - t0, 1), 'cols': cols,
            'hist_tail': hist[-3:], 'lb_first': hist[0]['lb'] if hist else None,
            'n_seeds': nseed0, 'n_seeds_feasible': len(seeds)}


if __name__ == '__main__':
    lib, idx = sys.argv[1], [int(t) for t in sys.argv[2].split(',')]
    C = PC.Config(core.alice_from(lib, idx))
    t = time.time()
    cone = FastCone(C, G=np.eye(3))
    res = run_cg(C, cone, seed_proj=True)
    res.pop('cols')
    print(json.dumps(res), '%.1fs' % (time.time() - t))


def lp_dual_ipm(masks, nbits):
    """Fractional cover LP (min sum x, A x >= 1, x >= 0) solved by the HiGHS
    interior-point method WITHOUT crossover: the returned row duals are close
    to the analytic centre of the optimal dual face (stabilised duals for
    degenerate column generation).  Returns (value, mu >= 0)."""
    import highspy
    masks = maximal_masks(masks)
    starts, index = [0], []
    for mk in masks:
        x = mk
        while x:
            low = x & -x
            index.append(low.bit_length() - 1)
            x ^= low
        starts.append(len(index))
    h = highspy.Highs()
    h.setOptionValue('output_flag', False)
    h.setOptionValue('solver', 'ipm')
    h.setOptionValue('run_crossover', 'off')
    lp = highspy.HighsLp()
    n = len(masks)
    lp.num_col_ = n
    lp.num_row_ = nbits
    lp.col_cost_ = np.ones(n)
    lp.col_lower_ = np.zeros(n)
    lp.col_upper_ = np.full(n, highspy.kHighsInf)
    lp.row_lower_ = np.ones(nbits)
    lp.row_upper_ = np.full(nbits, highspy.kHighsInf)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = np.array(starts, dtype=np.int32)
    lp.a_matrix_.index_ = np.array(index, dtype=np.int32)
    lp.a_matrix_.value_ = np.ones(len(index))
    h.passModel(lp)
    h.run()
    sol = h.getSolution()
    mu = np.maximum(np.array(sol.row_dual), 0)
    val = h.getInfo().objective_function_value
    return float(val), mu


def symmetry_perms(C, nroots=12):
    """Word permutations induced by monomial unitaries P diag(1, z2, z3) (z in the
    nroots-th roots of unity), optionally composed with complex conjugation,
    that map the set of Alice bases onto itself (basis by basis, so shared rays
    across settings are handled).  Each maps W onto itself (U K(w) U^dag = K(pi(w)))."""
    import itertools
    z = [np.exp(2j * np.pi * k / nroots) for k in range(nroots)]
    perms, seen = [], set()
    widx = {w: i for i, w in enumerate(C.words)}
    bases = C.alice
    m = C.m

    def match_basis(img):
        """setting x2 and outcome map o -> o2 with img[o] ~ bases[x2][o2], or None"""
        for x2 in range(m):
            omap = []
            for v in img:
                hit = [o2 for o2, a in enumerate(bases[x2]) if abs(abs(np.vdot(a, v)) - 1) < 1e-8]
                if len(hit) != 1:
                    break
                omap.append(hit[0])
            else:
                if len(set(omap)) == 3:
                    return x2, omap
        return None
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for a in range(nroots):
            for b in range(nroots):
                U = Pm @ np.diag([1, z[a], z[b]])
                for cj in (False, True):
                    xmap, omaps = {}, {}
                    ok = True
                    for x in range(m):
                        img = [U @ (np.conj(r) if cj else r) for r in bases[x]]
                        mb = match_basis(img)
                        if mb is None:
                            ok = False
                            break
                        xmap[x], omaps[x] = mb
                    if not ok or len(set(xmap.values())) != m:
                        continue
                    wp = []
                    for w in C.words:
                        w2 = [None] * m
                        for x, o in enumerate(w):
                            w2[xmap[x]] = omaps[x][o]
                        wp.append(widx[tuple(w2)])
                    key = tuple(wp)
                    if key not in seen:
                        seen.add(key)
                        perms.append(wp)
    return perms
