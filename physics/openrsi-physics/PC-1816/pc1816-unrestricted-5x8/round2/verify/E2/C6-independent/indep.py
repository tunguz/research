#!/usr/bin/env python3
"""Independent re-check of claim C6 (track E2), written from scratch.

Own components (nothing imported from the track's code):
  * E57 library rebuilt in exact Z[zeta6] arithmetic (zeta = exp(i pi/3));
    rays deduplicated by exact proportionality, bases = mutually orthogonal
    triples (exact), same enumeration order as search/library_sweep.py.
  * Generators of C(T) at G = I built exactly: special lines = common
    perpendiculars cross(conj a, conj b) of every pair of distinct slot rays
    (same-basis pairs included), deduplicated exactly; planes = one per
    distinct slot ray.  Incidence (which words each generator hits) exact.
  * Cone oracle: HiGHS LP (scipy) with a cutting-plane outer description of
    the 2x2 PSD blocks of the planes; I may be matched up to EPS per
    coordinate.  A set is declared infeasible only when the LP (a relaxation)
    is infeasible; ambiguous/odd cases are declared feasible.  So the oracle
    errs on the FEASIBLE side, the safe direction for an upper bound on
    max_T mu(T).
  * Pricing: exhaustive branch and bound over closed word sets (closure under
    the generator set), memoised on the generator mask; returns the exact
    maximum (or an upper bound if a node cap is hit).
Numerical (floating-point LP)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import itertools
import json
import time

import numpy as np
from scipy.optimize import linprog

# ---------------------------------------------------------------- Z[zeta6]
ZERO = (0, 0)
VALS = [ZERO, (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]   # 0, z^0..z^5


def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + b * d)


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zconj(x):
    return (x[0] + x[1], -x[1])


def zc(x):
    return complex(x[0] + 0.5 * x[1], np.sqrt(3) / 2 * x[1])


def inner(a, b):
    s = ZERO
    for i in range(3):
        s = zadd(s, zmul(zconj(a[i]), b[i]))
    return s


def cross(a, b):
    return (zsub(zmul(a[1], b[2]), zmul(a[2], b[1])),
            zsub(zmul(a[2], b[0]), zmul(a[0], b[2])),
            zsub(zmul(a[0], b[1]), zmul(a[1], b[0])))


def iszero(v):
    return all(x == ZERO for x in v)


def prop(a, b):
    return iszero(cross(a, b))


def library():
    rays = []
    for v in itertools.product(VALS, repeat=3):
        if iszero(v):
            continue
        if not any(prop(v, r) for r in rays):
            rays.append(v)
    return rays


def bases_of(rays):
    n = len(rays)
    O = [[inner(rays[i], rays[j]) == ZERO for j in range(n)] for i in range(n)]
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not O[i][j]:
                continue
            for k in range(j + 1, n):
                if O[i][k] and O[j][k]:
                    out.append((i, j, k))
    return out


def tocplx(v):
    x = np.array([zc(t) for t in v])
    return x / np.linalg.norm(x)


def herm(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag,
                     M[1, 2].real, M[1, 2].imag])


E2B = [np.array([[1, 0], [0, 0]], complex), np.array([[0, 0], [0, 1]], complex),
       np.array([[0, 1], [1, 0]], complex), np.array([[0, 1j], [-1j, 0]], complex)]


def cut_row(u):
    u0, u1 = u
    z = np.conj(u0) * u1
    return np.array([abs(u0) ** 2, abs(u1) ** 2, 2 * z.real, -2 * z.imag])


def bloch_u(n):
    x, y, z = n
    th = np.arccos(max(-1.0, min(1.0, z)))
    ph = np.arctan2(y, x)
    return (np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2))


INIT_DIRS = []
for _n in itertools.product([-1, 0, 1], repeat=3):
    if any(_n):
        _n = np.array(_n, float)
        INIT_DIRS.append(_n / np.linalg.norm(_n))
INIT_CUTS = [cut_row(bloch_u(n)) for n in INIT_DIRS]    # 26 directions

EPS = 1e-7        # per-coordinate slack in G = sum(generators)
EIG_TOL = 1e-7    # accept plane blocks with min eigenvalue >= -EIG_TOL
MAX_CUT_IT = 80


class Orbit:
    def __init__(self, RAYS, BASES, idx):
        self.idx = tuple(idx)
        self.slots = [RAYS[r] for b in idx for r in BASES[b]]
        self.m = len(idx)
        self.words = list(itertools.product(range(3), repeat=self.m))
        dr, slot_dr = [], []
        for a in self.slots:
            for k, r in enumerate(dr):
                if prop(a, r):
                    slot_dr.append(k)
                    break
            else:
                dr.append(a)
                slot_dr.append(len(dr) - 1)
        self.dr, self.slot_dr = dr, slot_dr
        lines = []
        ns = len(self.slots)
        for s, t in itertools.combinations(range(ns), 2):
            a, b = self.slots[s], self.slots[t]
            if prop(a, b):
                continue
            v = cross(tuple(zconj(x) for x in a), tuple(zconj(x) for x in b))
            assert inner(a, v) == ZERO and inner(b, v) == ZERO
            if not any(prop(v, u) for u in lines):
                lines.append(v)
        self.lines = lines
        kill = []
        for v in lines:
            kill.append(frozenset(s for s, a in enumerate(self.slots) if inner(a, v) == ZERO))
        for k in range(len(dr)):
            kill.append(frozenset(s for s in range(ns) if slot_dr[s] == k))
        self.kill = kill
        self.nl, self.ng = len(lines), len(kill)
        self.elig = []
        for w in self.words:
            sl = set(3 * x + o for x, o in enumerate(w))
            msk = 0
            for g, K in enumerate(kill):
                if sl & K:
                    msk |= 1 << g
            self.elig.append(msk)
        # floating data
        self.Lh = [herm(np.outer(tocplx(v), tocplx(v).conj())) for v in lines]
        self.Pmap = []
        for a in dr:
            ac = tocplx(a)
            _, _, Vh = np.linalg.svd(ac.conj().reshape(1, 3))
            B = Vh[1:].conj().T
            assert np.allclose(ac.conj() @ B, 0, atol=1e-12)
            assert np.allclose(B.conj().T @ B, np.eye(2), atol=1e-12)
            self.Pmap.append(np.array([herm(B @ e @ B.conj().T) for e in E2B]).T)
        self.gvec = herm(np.eye(3, dtype=complex))
        self.cache = {}
        self.stats = {'lp': 0, 'odd': 0, 'cut_cap': 0, 'calls': 0}

    def feasible(self, E):
        if E == 0:
            return False
        r = self.cache.get(E)
        if r is not None:
            return r
        self.stats['calls'] += 1
        Ls = [g for g in range(self.nl) if (E >> g) & 1]
        Ps = [g - self.nl for g in range(self.nl, self.ng) if (E >> g) & 1]
        nL, nP = len(Ls), len(Ps)
        nv = nL + 4 * nP + 9
        Aeq = np.zeros((9, nv))
        for q, g in enumerate(Ls):
            Aeq[:, q] = self.Lh[g]
        for q, p in enumerate(Ps):
            Aeq[:, nL + 4 * q: nL + 4 * q + 4] = self.Pmap[p]
        Aeq[:, nL + 4 * nP:] = np.eye(9)
        bounds = [(0, None)] * nL + [(None, None)] * (4 * nP) + [(-EPS, EPS)] * 9
        cuts = [list(INIT_CUTS) for _ in range(nP)]
        ok = None
        for it in range(MAX_CUT_IT):
            if nP:
                rows = []
                for q in range(nP):
                    for cr in cuts[q]:
                        row = np.zeros(nv)
                        row[nL + 4 * q: nL + 4 * q + 4] = -cr
                        rows.append(row)
                Aub = np.array(rows)
                bub = np.zeros(len(rows))
            else:
                Aub = bub = None
            self.stats['lp'] += 1
            res = linprog(np.zeros(nv), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=self.gvec,
                          bounds=bounds, method='highs')
            if res.status == 2:
                ok = False
                break
            if res.status != 0:
                self.stats['odd'] += 1
                ok = True
                break
            if not nP:
                ok = True
                break
            x = res.x
            allpsd = True
            for q in range(nP):
                x0, x1, x2, x3 = x[nL + 4 * q: nL + 4 * q + 4]
                X = np.array([[x0, x2 + 1j * x3], [x2 - 1j * x3, x1]])
                ev, U = np.linalg.eigh(X)
                if ev[0] < -EIG_TOL:
                    allpsd = False
                    cuts[q].append(cut_row((U[0, 0], U[1, 0])))
            if allpsd:
                ok = True
                break
        if ok is None:
            self.stats['cut_cap'] += 1
            ok = True
        self.cache[E] = ok
        return ok


def price(orb, mu, U_claim=None, node_cap=2_000_000):
    """Exact max over feasible word sets T of mu(T) (closed-set B&B).
    mu: dict word -> weight (>0).  Returns dict."""
    S0 = [w for w, x in mu.items() if x > 0]
    S = [w for w in S0 if orb.feasible(orb.elig[w])]
    dropped = [w for w in S0 if w not in S]
    wt = {w: mu[w] for w in S}
    elig = {w: orb.elig[w] for w in S}
    best, bestT = 0.0, None
    visited = set()
    viol = []
    nodes = 0
    stack = []
    for w in sorted(S, key=lambda w: wt[w]):
        stack.append(elig[w])
    capped = False
    open_bound = 0.0
    while stack:
        E = stack.pop()
        if E in visited:
            continue
        visited.add(E)
        T = [w for w in S if (elig[w] & E) == E]
        wT = sum(wt[w] for w in T)
        cand = [w for w in S if (elig[w] & E) != E and (elig[w] & E) != 0]
        bound = wT + sum(wt[w] for w in cand)
        if bound <= best + 1e-12:
            continue
        nodes += 1
        if nodes > node_cap:
            capped = True
            open_bound = max(open_bound, bound)
            continue
        if not orb.feasible(E):
            continue
        if wT > best:
            best, bestT = wT, T
        if U_claim is not None and wT > U_claim + 1e-9:
            viol.append([sorted(T), wT])
        ch = {}
        for w in cand:
            E2 = E & elig[w]
            if E2 not in visited and E2 not in ch:
                ch[E2] = sum(wt[u] for u in S if (elig[u] & E2) == E2)
        for E2 in sorted(ch, key=lambda e: ch[e]):
            stack.append(E2)
    U = max(best, open_bound) if capped else best
    return {'U': U, 'best': best, 'bestT': sorted(bestT) if bestT else None, 'exact': not capped,
            'nodes': nodes, 'dropped_unexcludable': dropped, 'viol': viol[:20], 'n_viol': len(viol)}
