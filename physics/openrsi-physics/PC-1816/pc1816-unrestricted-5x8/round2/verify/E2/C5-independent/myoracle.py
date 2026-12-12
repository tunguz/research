#!/usr/bin/env python3
"""Independent re-implementation (verifier C5) of the G = I exclusion model.

Written from the model description only (no import of the track's code):
  * E57 library: rays with entries in {0} u 6th roots of unity, deduplicated
    up to phase in itertools.product order; bases = orthonormal triples
    (i<j<k) in lexicographic order.
  * Alice settings = bases idx (in order), outcomes in basis order; words in
    itertools.product order (last setting fastest).
  * Generators: special lines = common perpendiculars conj(a x b) of every
    pair of non-parallel slot rays (includes Alice rays themselves), plus the
    planes a-perp of the distinct Alice rays.  A line hits a word iff it is
    orthogonal to one of the word's rays; a plane a-perp hits a word iff the
    word contains a.
  * T is excludable by one Bob setting at G = I iff I lies in
        cone{v v^dag : v line hitting all of T} + sum PSD(a-perp : a in all of T).
Feasibility oracle: NOT conic.  Dual separation LP solved with HiGHS
(scipy.optimize.linprog):  min tr K  s.t. v^dag K v >= 0 for every eligible
line, u^dag K u >= 0 for cutting-plane vectors u in each eligible plane,
-1 <= K-parameters <= 1; plane PSD constraints enforced by eigenvector cuts
until no cut is violated by more than 1e-11.  T is declared INFEASIBLE only if
a separator with tr K <= -MARGIN satisfies every constraint (safe direction for
lower bounds: ambiguous cases count as feasible)."""
import itertools
import numpy as np
from scipy.optimize import linprog

TOL = 1e-9
MARGIN = 1e-6


def e57():
    w = np.exp(2j * np.pi / 6)
    vals = [0] + [w ** k for k in range(6)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=complex)
        n = np.linalg.norm(v)
        if n < 1e-9:
            continue
        v = v / n
        if any(abs(abs(np.vdot(r, v)) - 1) < TOL for r in rays):
            continue
        rays.append(v)
    R = np.array(rays)
    Gm = np.abs(R.conj() @ R.T) < TOL
    bases = []
    n = len(rays)
    for i in range(n):
        for j in range(i + 1, n):
            if not Gm[i, j]:
                continue
            for k in range(j + 1, n):
                if Gm[i, k] and Gm[j, k]:
                    bases.append((i, j, k))
    return rays, bases


def row(v):
    """Coefficients of v^dag K v in the 9 real parameters of K."""
    v = np.asarray(v, dtype=complex)
    v = v / np.linalg.norm(v)
    r = [abs(v[0]) ** 2, abs(v[1]) ** 2, abs(v[2]) ** 2]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        c = np.conj(v[i]) * v[j]
        r += [2 * c.real, -2 * c.imag]
    return r


def kmat(k):
    K = np.zeros((3, 3), dtype=complex)
    K[0, 0], K[1, 1], K[2, 2] = k[0], k[1], k[2]
    p = 3
    for i, j in ((0, 1), (0, 2), (1, 2)):
        K[i, j] = k[p] + 1j * k[p + 1]
        K[j, i] = np.conj(K[i, j])
        p += 2
    return K


def plane_basis(a):
    a = a / np.linalg.norm(a)
    # orthonormal basis of a-perp (vectors u with a^dag u = 0)
    M = np.eye(3, dtype=complex) - np.outer(a, a.conj())
    w, V = np.linalg.eigh(M)
    return V[:, 1:3]          # eigenvalue-1 eigenvectors


GRID = []
for th in np.linspace(0, np.pi, 7):
    for ph in np.linspace(0, 2 * np.pi, 8, endpoint=False):
        GRID.append(np.array([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)]))
        if th in (0.0,) or abs(th - np.pi) < 1e-12:
            break


class Config:
    def __init__(self, rays, bases, idx):
        self.idx = list(idx)
        self.alice = [[rays[i] for i in bases[b]] for b in idx]
        self.ray_ids = [[i for i in bases[b]] for b in idx]
        self.m = len(idx)
        self.slots = [(x, o) for x in range(self.m) for o in range(3)]
        self.slotvec = [self.alice[x][o] for x, o in self.slots]
        self.words = list(itertools.product(range(3), repeat=self.m))
        # special lines
        lines = []
        for (s1, a), (s2, b) in itertools.combinations(list(enumerate(self.slotvec)), 2):
            if abs(abs(np.vdot(a, b)) - 1) < TOL:
                continue
            c = np.conj(np.cross(a, b))
            nc = np.linalg.norm(c)
            if nc < 1e-12:
                continue
            c = c / nc
            if any(abs(abs(np.vdot(c, d)) - 1) < TOL for d in lines):
                continue
            lines.append(c)
        self.lines = lines
        distinct = []
        for a in self.slotvec:
            if not any(abs(abs(np.vdot(a, d)) - 1) < TOL for d in distinct):
                distinct.append(a)
        self.distinct = distinct
        self.planes = [plane_basis(a) for a in distinct]
        nl = len(lines)
        self.nl = nl
        # per (slot) which generators hit it
        slot_gen = []
        for s, a in enumerate(self.slotvec):
            g = 0
            for q, v in enumerate(lines):
                if abs(np.vdot(a, v)) < TOL:
                    g |= 1 << q
            for q, d in enumerate(distinct):
                if abs(abs(np.vdot(a, d)) - 1) < TOL:
                    g |= 1 << (nl + q)
            slot_gen.append(g)
        self.slot_gen = slot_gen
        self.elig = []
        for w in self.words:
            g = 0
            for x, o in enumerate(w):
                g |= slot_gen[3 * x + o]
            self.elig.append(g)
        self.cache = {}
        self.stats = {'calls': 0, 'lp_solves': 0, 'infeasible': 0, 'feasible': 0, 'ambiguous': 0,
                      'min_infeasible_margin': None, 'max_cut_iters': 0}

    def decide(self, E):
        """True = feasible (or ambiguous), False = infeasible with margin."""
        if E in self.cache:
            return self.cache[E][0]
        self.stats['calls'] += 1
        Ls = []
        Ps = []
        x = E
        while x:
            low = x & -x
            g = low.bit_length() - 1
            (Ls if g < self.nl else Ps).append(g)
            x ^= low
        rows = [row(self.lines[g]) for g in Ls]
        Ub = [self.planes[g - self.nl] for g in Ps]
        for U in Ub:
            for u in GRID:
                rows.append(row(U @ u))
        c = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0], dtype=float)
        res_val = None
        verdict = True
        for it in range(400):
            if rows:
                A = -np.array(rows)
                b = np.zeros(len(rows))
                res = linprog(c, A_ub=A, b_ub=b, bounds=[(-1, 1)] * 9, method='highs')
            else:
                res = linprog(c, bounds=[(-1, 1)] * 9, method='highs')
            self.stats['lp_solves'] += 1
            if res.status != 0:
                verdict, res_val = True, None
                self.stats['ambiguous'] += 1
                break
            opt = res.fun
            res_val = opt
            if opt > -1e-7:
                verdict = True
                break
            K = kmat(res.x)
            viol = False
            maxviol = 0.0
            for U in Ub:
                M = U.conj().T @ K @ U
                w, V = np.linalg.eigh(M)
                if w[0] < 0:
                    maxviol = max(maxviol, -w[0])
                if w[0] < -1e-11:
                    rows.append(row(U @ V[:, 0]))
                    viol = True
            lineviol = max([-np.real(np.vdot(self.lines[g], K @ self.lines[g])) for g in Ls] + [0.0])
            # repaired separator K + delta*I with delta = maxviol + lineviol satisfies every
            # constraint; its trace is opt + 3*delta
            delta = maxviol + lineviol
            if opt + 3 * delta <= -MARGIN:
                verdict = False
                res_val = opt + 3 * delta
                break
            if not viol:
                verdict = True
                self.stats['ambiguous'] += 1
                break
            self.stats['max_cut_iters'] = max(self.stats['max_cut_iters'], it + 1)
        else:
            verdict = True
            self.stats['ambiguous'] += 1
        if verdict:
            self.stats['feasible'] += 1
        else:
            self.stats['infeasible'] += 1
            m = -res_val
            mm = self.stats['min_infeasible_margin']
            self.stats['min_infeasible_margin'] = m if mm is None else min(mm, m)
        self.cache[E] = (verdict, res_val)
        return verdict

    def price(self, mu, eps=1e-12):
        """Exhaustive max mu(T) over feasible T within supp(mu) (apriori BFS)."""
        S = [int(i) for i in np.argsort(-mu) if mu[i] > eps]
        val = {j: mu[S[j]] for j in range(len(S))}
        level = {}
        best, bestT = 0.0, None
        for j in range(len(S)):
            E = self.elig[S[j]]
            if self.decide(E):
                level[(j,)] = E
                if val[j] > best:
                    best, bestT = val[j], (j,)
        n_feas = {1: len(level)}
        k = 1
        while level:
            new = {}
            for T in sorted(level):
                ET = level[T]
                for j in range(T[-1] + 1, len(S)):
                    cand = T + (j,)
                    ok = True
                    for q in range(len(cand) - 1):
                        sub = cand[:q] + cand[q + 1:]
                        if sub not in level:
                            ok = False
                            break
                    if not ok:
                        continue
                    E = ET & self.elig[S[j]]
                    if self.decide(E):
                        new[cand] = E
                        s = sum(val[t] for t in cand)
                        if s > best:
                            best, bestT = s, cand
            k += 1
            level = new
            if level:
                n_feas[k] = len(level)
        return best, ([S[t] for t in bestT] if bestT else None), n_feas, len(S)
