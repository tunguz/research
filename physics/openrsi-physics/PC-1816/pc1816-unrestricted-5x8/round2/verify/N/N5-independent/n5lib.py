#!/usr/bin/env python3
"""Verifier N5 (independent code, NUMERICAL).

Own implementation of: Alice words, special lines (common perpendiculars of
any two non-parallel Alice rays), plane generators PSD(a^perp), the cone test
G in C(T) as a MIN-DISTANCE SOCP (decision: Frobenius distance <= tol, not a
solver status), the set W, its Gell-Mann support functions, the fractional
cover LP solved in its DUAL form (max sum mu, mu(c) <= 1), a DFS
branch-and-bound pricing, and a robust (all of W) column generation with
lazily added exact word constraints.

Only the library ray/basis ORDER is imported from round one's
search/library_sweep.py (input data).  Nothing from round2/anystate is used.
Solver: Clarabel called directly (own matrices); SCS for spot checks.
"""
import itertools
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'

import numpy as np
import scipy.sparse as sp
import clarabel
from scipy.optimize import linprog

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))

S2 = np.sqrt(2.0)
TOL = 1e-9


def vecF(M):
    """Isometry Herm(3) with Frobenius norm -> R^9."""
    M = np.asarray(M)
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     S2 * M[0, 1].real, S2 * M[0, 1].imag, S2 * M[0, 2].real, S2 * M[0, 2].imag,
                     S2 * M[1, 2].real, S2 * M[1, 2].imag])


def matF(v):
    M = np.zeros((3, 3), complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    M[0, 1] = (v[3] + 1j * v[4]) / S2
    M[0, 2] = (v[5] + 1j * v[6]) / S2
    M[1, 2] = (v[7] + 1j * v[8]) / S2
    M[1, 0], M[2, 0], M[2, 1] = np.conj(M[0, 1]), np.conj(M[0, 2]), np.conj(M[1, 2])
    return M


SIG = [np.eye(2, dtype=complex), np.array([[1, 0], [0, -1]], complex),
       np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]], complex)]


def perp_basis(a):
    """Two orthonormal vectors u with <a,u> = 0 (Gram-Schmidt on e1,e2,e3)."""
    a = np.asarray(a, complex) / np.linalg.norm(a)
    out = []
    for k in range(3):
        e = np.zeros(3, complex)
        e[k] = 1
        u = e - a * np.vdot(a, e)
        for q in out:
            u = u - q * np.vdot(q, u)
        n = np.linalg.norm(u)
        if n > 1e-6:
            out.append(u / n)
        if len(out) == 2:
            break
    U = np.array(out).T
    assert np.allclose(a.conj() @ U, 0, atol=1e-12)
    return U


def plane_gens(U):
    """9x4 real: vecF(U (sum_j y_j sigma_j / 2) U^dag) = M @ y; PSD iff y0 >= |y1:3|."""
    return np.array([vecF(U @ (s / 2) @ U.conj().T) for s in SIG]).T


def library_alice(lib, idx):
    import library_sweep as LS
    rays = LS.library(lib)
    bases = LS.bases_of(rays)
    return [[np.asarray(rays[i], complex) for i in bases[b]] for b in idx]


class Cfg:
    def __init__(self, alice):
        self.alice = [[np.asarray(v, complex) / np.linalg.norm(v) for v in B] for B in alice]
        m = self.m = len(self.alice)
        for B in self.alice:
            for a, b in itertools.combinations(B, 2):
                assert abs(np.vdot(a, b)) < 1e-9
        self.words = list(itertools.product(range(3), repeat=m))
        self.nw = len(self.words)
        self.has = {}
        for x in range(m):
            for o in range(3):
                mk = 0
                for i, w in enumerate(self.words):
                    if w[x] == o:
                        mk |= 1 << i
                self.has[(x, o)] = mk
        slots = [(x, o) for x in range(m) for o in range(3)]
        rays = [self.alice[x][o] for (x, o) in slots]

        def par(a, b):
            return abs(abs(np.vdot(a, b)) - 1) < TOL

        def orth(a, b):
            return abs(np.vdot(a, b)) < TOL
        lines = []
        for i in range(len(rays)):
            for j in range(i + 1, len(rays)):
                if par(rays[i], rays[j]):
                    continue
                v = np.conj(np.cross(rays[i], rays[j]))
                v = v / np.linalg.norm(v)
                assert orth(rays[i], v) and orth(rays[j], v)
                if not any(par(v, u) for u in lines):
                    lines.append(v)
        self.lines = lines
        self.line_mask = []
        for v in lines:
            mk = 0
            for s, a in zip(slots, rays):
                if orth(a, v):
                    mk |= self.has[s]
            self.line_mask.append(mk)
        prays, pmask = [], []
        for s, a in zip(slots, rays):
            k = next((k for k, b in enumerate(prays) if par(a, b)), None)
            if k is None:
                prays.append(a)
                pmask.append(self.has[s])
            else:
                pmask[k] |= self.has[s]
        self.prays = prays
        self.plane_mask = pmask
        self.nl = len(lines)
        self.gmask = self.line_mask + self.plane_mask
        self.ng = len(self.gmask)
        self.Lv = [vecF(np.outer(v, v.conj())) for v in lines]
        self.Pm = [plane_gens(perp_basis(a)) for a in prays]
        # slot planes for the W constraints
        self.slotP = {(x, o): plane_gens(perp_basis(self.alice[x][o])) for x in range(m) for o in range(3)}
        self.elig = []
        for w in range(self.nw):
            e = 0
            for g, mk in enumerate(self.gmask):
                if (mk >> w) & 1:
                    e |= 1 << g
            self.elig.append(e)


def _st(tol=1e-10, max_iter=300):
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.max_iter = max_iter
    st.tol_gap_abs = tol
    st.tol_gap_rel = tol
    st.tol_feas = tol
    st.tol_infeas_abs = 1e-10
    st.tol_infeas_rel = 1e-10
    return st


class Builder:
    """Accumulates  A x + s = b, s in cones  (Clarabel form) block by block."""

    def __init__(self):
        self.nv = 0
        self.blocks = []    # (kind, rows list of (dict var->coef), b list, dim)

    def var(self, n):
        i = self.nv
        self.nv += n
        return i

    def add(self, kind, rows, b, dim=None):
        self.blocks.append((kind, rows, b, dim))

    def build(self):
        order = {'z': 0, 'l': 1, 'q': 2}
        blocks = sorted(self.blocks, key=lambda t: order[t[0]])
        R, C, V, B = [], [], [], []
        cones = []
        r = 0
        nz = sum(len(bl[1]) for bl in blocks if bl[0] == 'z')
        nl = sum(len(bl[1]) for bl in blocks if bl[0] == 'l')
        for kind, rows, b, dim in blocks:
            for row, bb in zip(rows, b):
                for j, c in row.items():
                    if c != 0:
                        R.append(r); C.append(j); V.append(c)
                B.append(bb)
                r += 1
            if kind == 'q':
                cones.append(clarabel.SecondOrderConeT(len(rows)))
        head = []
        if nz:
            head.append(clarabel.ZeroConeT(nz))
        if nl:
            head.append(clarabel.NonnegativeConeT(nl))
        A = sp.csc_matrix((V, (R, C)), shape=(r, self.nv))
        return A, np.array(B, float), head + cones


def solve(bld, q, tol=1e-10, max_iter=300):
    A, b, cones = bld.build()
    P = sp.csc_matrix((bld.nv, bld.nv))
    s = clarabel.DefaultSolver(P, q, A, b, cones, _st(tol, max_iter))
    sol = s.solve()
    return str(sol.status).split('.')[-1], np.array(sol.x), sol.obj_val


def add_cone_member(bld, cfg, gvars_or_vec, Ls, Ps, dist_var=None):
    """Impose  vecF(G) - vecF(sum_l c_l L_l + sum_p P_p y_p) = r,  with (dist, r) in SOC
    if dist_var given, else r = 0.  gvars_or_vec: int (start of 9 G variables) or a 9-vector."""
    c0 = bld.var(len(Ls))
    y0 = bld.var(4 * len(Ps))
    rows, b = [], []
    r0 = bld.var(9) if dist_var is not None else None
    for i in range(9):
        row = {}
        for q, l in enumerate(Ls):
            row[c0 + q] = cfg.Lv[l][i]
        for q, p in enumerate(Ps):
            for j in range(4):
                row[y0 + 4 * q + j] = row.get(y0 + 4 * q + j, 0.0) + cfg.Pm[p][i, j]
        if isinstance(gvars_or_vec, int):
            row[gvars_or_vec + i] = -1.0
            bb = 0.0
        else:
            bb = float(gvars_or_vec[i])
        if r0 is not None:
            row[r0 + i] = 1.0
        rows.append(row)
        b.append(bb)
    bld.add('z', rows, b)
    if Ls:
        bld.add('l', [{c0 + q: -1.0} for q in range(len(Ls))], [0.0] * len(Ls))
    for q in range(len(Ps)):
        bld.add('q', [{y0 + 4 * q + j: -1.0} for j in range(4)], [0.0] * 4)
    if dist_var is not None:
        bld.add('q', [{dist_var: -1.0}] + [{r0 + i: -1.0} for i in range(9)], [0.0] * 10)


def add_word(bld, cfg, gvar, w):
    """vecF(G) = sum_x P_{x,w_x} y_x, y_x in SOC(4)."""
    word = cfg.words[w]
    y0 = bld.var(4 * cfg.m)
    rows = []
    for i in range(9):
        row = {gvar + i: -1.0}
        for x in range(cfg.m):
            M = cfg.slotP[(x, word[x])]
            for j in range(4):
                row[y0 + 4 * x + j] = M[i, j]
        rows.append(row)
    bld.add('z', rows, [0.0] * 9)
    for x in range(cfg.m):
        bld.add('q', [{y0 + 4 * x + j: -1.0} for j in range(4)], [0.0] * 4)


def gellmann():
    L = []
    for i in range(3):
        for j in range(i + 1, 3):
            M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; L.append(M)
            M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


def W_problem(cfg, words=None, D=None):
    """max tr(D G) over tr G = 1, G in K(w) for the given words (default all)."""
    bld = Builder()
    g = bld.var(9)
    bld.add('z', [{g: 1.0, g + 1: 1.0, g + 2: 1.0}], [1.0])
    for w in (range(cfg.nw) if words is None else words):
        add_word(bld, cfg, g, w)
    q = np.zeros(bld.nv)
    if D is not None:
        q[g:g + 9] = -vecF(D)
    st, x, ov = solve(bld, q, tol=1e-9)
    return st, (matF(x[g:g + 9]) if len(x) else None), (-ov if D is not None else None)


def W_supports(cfg, words=None):
    out = []
    for D in gellmann():
        for sg in (1, -1):
            st, G, val = W_problem(cfg, words, sg * D)
            out.append((st, val, G))
    return out


def word_dist(cfg, G, w):
    """Frobenius distance from G to K(w)."""
    bld = Builder()
    d = bld.var(1)
    word = cfg.words[w]
    y0 = bld.var(4 * cfg.m)
    r0 = bld.var(9)
    gv = vecF(G)
    rows = []
    for i in range(9):
        row = {r0 + i: 1.0}
        for x in range(cfg.m):
            M = cfg.slotP[(x, word[x])]
            for j in range(4):
                row[y0 + 4 * x + j] = M[i, j]
        rows.append(row)
    bld.add('z', rows, list(gv))
    for x in range(cfg.m):
        bld.add('q', [{y0 + 4 * x + j: -1.0} for j in range(4)], [0.0] * 4)
    bld.add('q', [{d: -1.0}] + [{r0 + i: -1.0} for i in range(9)], [0.0] * 10)
    q = np.zeros(bld.nv)
    q[d] = 1.0
    st, x, ov = solve(bld, q)
    return float(ov) if st in ('Solved', 'AlmostSolved') else None


class ConeTest:
    """feasible(E): fixed G (dist(G, cone(E)) <= tol) or robust (exists G in
    R = box  cap  K(w) for w in Swords, tr G = 1, with dist(G, cone(E)) <= tol)."""

    def __init__(self, cfg, G=None, box=None, Swords=(), tol=1e-6):
        self.cfg = cfg
        self.G = None if G is None else np.asarray(G, complex)
        self.box = box
        self.S = list(Swords)
        self.tol = tol
        self.cache = {}
        self.nsolve = 0
        self.dists = []
        self.bad_status = 0

    def gens(self, E):
        idx = [g for g in range(self.cfg.ng) if (E >> g) & 1]
        return [g for g in idx if g < self.cfg.nl], [g - self.cfg.nl for g in idx if g >= self.cfg.nl]

    def dist(self, E, want_G=False):
        Ls, Ps = self.gens(E)
        bld = Builder()
        d = bld.var(1)
        if self.G is None:
            g = bld.var(9)
            bld.add('z', [{g: 1.0, g + 1: 1.0, g + 2: 1.0}], [1.0])
            for D, lo, hi in self.box:
                dv = vecF(D)
                bld.add('l', [{g + i: dv[i] for i in range(9)}], [hi])
                bld.add('l', [{g + i: -dv[i] for i in range(9)}], [-lo])
            for w in self.S:
                add_word(bld, self.cfg, g, w)
            add_cone_member(bld, self.cfg, g, Ls, Ps, dist_var=d)
        else:
            g = None
            add_cone_member(bld, self.cfg, vecF(self.G), Ls, Ps, dist_var=d)
        q = np.zeros(bld.nv)
        q[d] = 1.0
        st, x, ov = solve(bld, q)
        self.nsolve += 1
        if st not in ('Solved', 'AlmostSolved'):
            self.bad_status += 1
            # conservative for lower bounds: treat as feasible (distance 0); logged
            return 0.0, None, st
        Gw = matF(x[g:g + 9]) if (want_G and g is not None) else None
        return float(x[d]), Gw, st

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        if E == 0:
            self.cache[E] = False
            return False
        dd, _, _ = self.dist(E)
        self.dists.append(dd)
        ok = dd <= self.tol
        self.cache[E] = ok
        return ok


def lp_cover_dual(cols, nw):
    """max sum mu  s.t.  mu(c) <= 1 for every column c, mu >= 0 (HiGHS).  Returns (value, mu)."""
    R, C = [], []
    for j, c in enumerate(cols):
        x = c
        while x:
            low = x & -x
            R.append(j); C.append(low.bit_length() - 1)
            x ^= low
    A = sp.csr_matrix((np.ones(len(R)), (R, C)), shape=(len(cols), nw))
    res = linprog(-np.ones(nw), A_ub=A, b_ub=np.ones(len(cols)), bounds=(0, None), method='highs')
    assert res.status == 0, res.message
    return -res.fun, np.maximum(res.x, 0)


def maximal(cols):
    cols = sorted(set(cols), key=lambda c: -bin(c).count('1'))
    out = []
    for c in cols:
        if not any((c & d) == c for d in out):
            out.append(c)
    return out


def closure(cfg, E):
    clo = (1 << cfg.nw) - 1
    for g in range(cfg.ng):
        if (E >> g) & 1:
            clo &= cfg.gmask[g]
    return clo


def price(cfg, mu, ct, node_budget=10 ** 6, deadline=None, collect=0):
    """DFS branch and bound: max mu(T) over T with ct.feasible(E(T)).  Returns
    (best, bestE, U, nodes, exact, extra) with U >= max mu(T) always; extra = up
    to `collect` further feasible E with weight > 1."""
    words = [int(w) for w in np.argsort(-mu, kind='stable') if mu[w] > 1e-10]
    allE = (1 << cfg.ng) - 1
    best = [0.0, None]
    extra = []
    nodes = [0]
    unexplored = [0.0]
    # individually feasible words only (a word alone infeasible cannot be in any T)
    words = [w for w in words if ct.feasible(cfg.elig[w])]
    stack = [(0, 0.0, allE)]
    while stack:
        pos, wT, E = stack.pop()
        rest = sum(mu[w] for w in words[pos:] if E & cfg.elig[w])
        if wT + rest <= best[0] + 1e-12:
            continue
        nodes[0] += 1
        if nodes[0] > node_budget or (deadline is not None and time.time() > deadline):
            unexplored[0] = max(unexplored[0], wT + rest)
            for p2, w2, E2 in stack:
                unexplored[0] = max(unexplored[0], w2 + sum(mu[w] for w in words[p2:] if E2 & cfg.elig[w]))
            return best[0], best[1], max(best[0], unexplored[0]), nodes[0], False, extra
        children = []
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & cfg.elig[w]
            if E2 == 0 or not ct.feasible(E2):
                continue
            wT2 = wT + mu[w]
            if wT2 > best[0]:
                best[0], best[1] = wT2, E2
            if collect and wT2 > 1 + 1e-7 and len(extra) < 50 * collect:
                extra.append((wT2, E2))
            children.append((q + 1, wT2, E2))
        # push in reverse so the heaviest-prefix child is explored first
        for ch in reversed(children):
            stack.append(ch)
    return best[0], best[1], best[0], nodes[0], True, extra


def cg_fixed(cfg, G, seconds=600, collect=10, node_budget=10 ** 6, log=None, init_cols=()):
    ct = ConeTest(cfg, G=G)
    nw = cfg.nw
    cols = maximal([1 << i for i in range(nw)] + list(init_cols))
    t0 = time.time()
    best_lb = 0.0
    hist = []
    complete = False
    while time.time() - t0 < seconds:
        val, mu = lp_cover_dual(cols, nw)
        best, bE, U, nodes, exact, extra = price(cfg, mu, ct, node_budget, deadline=t0 + seconds, collect=collect)
        lb = float(mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = dict(lp=val, best=best, U=U, nodes=nodes, exact=exact, lb=lb, ncols=len(cols), nsolve=ct.nsolve,
                   t=round(time.time() - t0, 1))
        hist.append(rec)
        if log:
            print(rec, file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            complete = True
            best_lb = max(best_lb, val)
            break
        if bE is None or best <= 1 + 1e-7:
            break
        new = [closure(cfg, bE)]
        seen = set(new)
        for wt, E in sorted(extra, key=lambda t: -t[0]):
            c = closure(cfg, E)
            if c not in seen:
                seen.add(c)
                new.append(c)
            if len(new) > collect:
                break
        cols = maximal(cols + new)
    return dict(value=best_lb, complete=complete, iters=len(hist), hist_tail=hist[-2:], cols=cols,
                nsolve=ct.nsolve, bad_status=ct.bad_status, time=round(time.time() - t0, 1), ct=ct)
