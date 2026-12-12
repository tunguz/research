#!/usr/bin/env python3
"""Independent re-implementation (verification of track C2 claim C8).

Fractional cover number over ALL Bob POVMs at the maximally entangled
state (G = I) for an Alice configuration taken from a ray library.

Written from scratch; it does NOT import the track's code or search/.
Only the library enumeration order is replicated (so that basis indices
mean the same thing).

Model.  Alice slots (x,i) with unit vectors a_{x,i}.  A word w = (w_x) is
excluded by a Bob POVM iff every (rank-one refined) POVM element b b^dag has
<a_{x,w_x}, b> = 0 for some x.  Generators: special lines (common
perpendiculars of pairs of distinct Alice rays) and planes a^perp (one per
distinct Alice ray).  A word set T is excludable iff I lies in the cone
spanned by the generators eligible for every word of T (lines: rank-one
c c^dag; planes: all PSD operators supported on the plane).

Feasibility oracle (different method from the track): an SOCP in real
coordinates.  A 2x2 Hermitian PSD block is a 4-dim Lorentz cone
[[s0+s3, s1+i s2],[s1-i s2, s0-s3]], s0 >= |(s1,s2,s3)|.  We minimise the
Frobenius distance between I and the cone (distance 0 iff feasible), with
exact shortcuts first (rank deficiency => infeasible; orthonormal triple of
lines, plane + parallel line, two orthogonal planes => feasible).
Solver: SCS (default) or CLARABEL via --solver.

Column generation: LP by HiGHS (scipy); columns seeded only with exactly
feasible POVMs (orthonormal line triples, plane + parallel line, orthogonal
plane pairs) plus singletons; pricing by my own branch and bound; Farley
lower bound sum(mu)/max(1, W) at every iteration.
"""
import argparse
import itertools
import json
import sys
import time

import numpy as np

TOL = 1e-9


def normalize(v):
    v = np.asarray(v, dtype=complex)
    return v / np.linalg.norm(v)


def library(name):
    if name == 'e57':
        vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    elif name == 'u12':
        vals = [0] + [np.exp(2j * np.pi * k / 12) for k in range(12)]
    elif name == 'gauss2':
        vals = [0, 1, -1, 1j, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
    elif name == 'real2':
        vals = [0, 1, -1, 2, -2]
    else:
        raise ValueError(name)
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=complex)
        if np.linalg.norm(v) < 1e-9:
            continue
        v = normalize(v)
        if not any(abs(abs(np.vdot(r, v)) - 1) < TOL for r in rays):
            rays.append(v)
    return rays


def bases(rays):
    n = len(rays)
    R = np.array(rays)
    O = np.abs(R.conj() @ R.T) < TOL
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if O[i, j]:
                for k in range(j + 1, n):
                    if O[i, k] and O[j, k]:
                        out.append((i, j, k))
    return out


def herm_vec(M):
    """Real 9-vector of a Hermitian 3x3 matrix with Frobenius-isometric weights."""
    r2 = np.sqrt(2.0)
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     r2 * M[0, 1].real, r2 * M[0, 2].real, r2 * M[1, 2].real,
                     r2 * M[0, 1].imag, r2 * M[0, 2].imag, r2 * M[1, 2].imag])


class Model:
    def __init__(self, alice, solver='SCS', thr=1e-5):
        self.m = m = len(alice)
        self.solver = solver
        self.thr = thr
        slots = [(x, i) for x in range(m) for i in range(3)]
        vec = {s: normalize(alice[s[0]][s[1]]) for s in slots}
        reps, cls = [], {}
        for s in slots:
            for p, r in enumerate(reps):
                if abs(abs(np.vdot(r, vec[s])) - 1) < TOL:
                    cls[s] = p
                    break
            else:
                cls[s] = len(reps)
                reps.append(vec[s])
        lines = []
        for r1, r2 in itertools.combinations(reps, 2):
            c = np.conj(np.cross(r1, r2))
            c = c / np.linalg.norm(c)
            if not any(abs(abs(np.vdot(c, l)) - 1) < TOL for l in lines):
                lines.append(c)
        self.reps, self.lines = reps, lines
        self.nl, self.npl = len(lines), len(reps)
        self.ng = self.nl + self.npl
        Z = []
        for c in lines:
            Z.append([s for s in slots if abs(np.vdot(vec[s], c)) < TOL])
        for p in range(len(reps)):
            Z.append([s for s in slots if cls[s] == p])
        self.Z = Z
        W = np.array(list(itertools.product(range(3), repeat=m)), dtype=int)
        self.W = W
        self.nw = len(W)
        killed = np.zeros((self.ng, self.nw), dtype=bool)
        for g in range(self.ng):
            for (x, i) in Z[g]:
                killed[g] |= (W[:, x] == i)
        self.killed = killed
        # bitmasks
        self.gmask = [self._tomask(killed[g]) for g in range(self.ng)]
        self.elig = []
        for w in range(self.nw):
            e = 0
            for g in range(self.ng):
                if killed[g, w]:
                    e |= 1 << g
            self.elig.append(e)
        # plane bases
        self.U = []
        for r in reps:
            _, _, vh = np.linalg.svd(r.conj()[None, :])
            self.U.append(np.array([vh[1].conj(), vh[2].conj()]).T)
        # generator real vectors for the SOCP
        self.Lvec = [herm_vec(np.outer(c, c.conj())) for c in lines]
        sx = np.array([[0, 1], [1, 0]], dtype=complex)
        sy = np.array([[0, 1j], [-1j, 0]], dtype=complex)
        sz = np.array([[1, 0], [0, -1]], dtype=complex)
        s0 = np.eye(2, dtype=complex)
        self.Pvec = []
        for U in self.U:
            self.Pvec.append(np.array([herm_vec(U @ S @ U.conj().T) for S in (s0, sx, sy, sz)]).T)  # 9x4
        self.Ivec = herm_vec(np.eye(3))
        # orthogonality among lines, line parallel to rep
        self.lorth = np.array([[abs(np.vdot(a, b)) < TOL for b in lines] for a in lines])
        self.par = {}
        for p, r in enumerate(reps):
            for l, c in enumerate(lines):
                if abs(abs(np.vdot(r, c)) - 1) < TOL:
                    self.par[p] = l
        self.rorth = np.array([[abs(np.vdot(a, b)) < TOL for b in reps] for a in reps])
        self.cache = {}
        self.nsocp = 0
        self.dist_log = []   # (dist, verdict)

    def _tomask(self, boolarr):
        return int(''.join('1' if b else '0' for b in boolarr[::-1]), 2) if boolarr.any() else 0

    def gens(self, E):
        return [g for g in range(self.ng) if (E >> g) & 1]

    def exact_feasible(self, E):
        G = self.gens(E)
        L = [g for g in G if g < self.nl]
        P = [g - self.nl for g in G if g >= self.nl]
        for p in P:
            if p in self.par and self.par[p] in L:
                return True
        for p, q in itertools.combinations(P, 2):
            if self.rorth[p, q]:
                return True
        Ls = set(L)
        for a, b in itertools.combinations(L, 2):
            if self.lorth[a, b]:
                for c in L:
                    if c > b and self.lorth[a, c] and self.lorth[b, c]:
                        return True
        return False

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        G = self.gens(E)
        L = [g for g in G if g < self.nl]
        P = [g - self.nl for g in G if g >= self.nl]
        span = [self.lines[g] for g in L] + [v for p in P for v in self.U[p].T]
        if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            self.cache[E] = False
            return False
        if self.exact_feasible(E):
            self.cache[E] = True
            return True
        d = self.distance(L, P)
        ok = d < self.thr
        self.dist_log.append((d, ok))
        self.cache[E] = ok
        return ok

    def distance(self, L, P):
        import cvxpy as cp
        self.nsocp += 1
        cons = []
        expr = 0
        if L:
            lam = cp.Variable(len(L), nonneg=True)
            expr = expr + np.array([self.Lvec[g] for g in L]).T @ lam
        for p in P:
            s = cp.Variable(4)
            cons.append(cp.SOC(s[0], s[1:]))
            expr = expr + self.Pvec[p] @ s
        t = cp.Variable()
        cons.append(cp.SOC(t, expr - self.Ivec))
        prob = cp.Problem(cp.Minimize(t), cons)
        if self.solver == 'SCS':
            prob.solve(solver=cp.SCS, eps_abs=1e-10, eps_rel=1e-10, max_iters=200000)
        else:
            prob.solve(solver=cp.CLARABEL)
        return float(t.value) if t.value is not None else 1.0

    def closure(self, E):
        c = (1 << self.nw) - 1
        for g in self.gens(E):
            c &= self.gmask[g]
        return c

    def seed_columns(self):
        """Exactly feasible POVMs only."""
        cols = set(1 << w for w in range(self.nw))
        for p, l in self.par.items():
            cols.add(self.gmask[l] & self.gmask[self.nl + p])
        for p, q in itertools.combinations(range(self.npl), 2):
            if self.rorth[p, q]:
                cols.add(self.gmask[self.nl + p] & self.gmask[self.nl + q])
        for a, b, c in itertools.combinations(range(self.nl), 3):
            if self.lorth[a, b] and self.lorth[a, c] and self.lorth[b, c]:
                cols.add(self.gmask[a] & self.gmask[b] & self.gmask[c])
        return maximal(list(cols))


def maximal(masks):
    masks = sorted(set(masks), key=lambda m: -bin(m).count('1'))
    out = []
    for m in masks:
        if not any((m | o) == o for o in out):
            out.append(m)
    return out


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


def lp(cols, nw):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    A = lil_matrix((nw, len(cols)))
    for j, m in enumerate(cols):
        for b in bits(m):
            A[b, j] = 1
    res = linprog(np.ones(len(cols)), A_ub=-A.tocsr(), b_ub=-np.ones(nw), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return res.fun, mu, res.x


def price(M, mu, node_limit=5_000_000, collect=20):
    """Exact max of mu(T) over excludable T (branch and bound over words).
    Returns (W, best list of (weight, E) for weights > 1, nodes, complete)."""
    words = [int(w) for w in np.argsort(-mu, kind='stable') if mu[w] > 1e-10]
    best = [0.0]
    found = []
    nodes = [0]
    allE = (1 << M.ng) - 1
    suffix = np.concatenate([np.cumsum([mu[w] for w in words][::-1])[::-1], [0.0]])

    class Stop(Exception):
        pass

    def rec(pos, wT, E):
        nodes[0] += 1
        if nodes[0] > node_limit:
            raise Stop
        # bound: remaining compatible words
        ub = wT
        for q in range(pos, len(words)):
            if M.elig[words[q]] & E:
                ub += mu[words[q]]
        if ub <= best[0] + 1e-12 and ub <= 1 + 1e-9:
            return
        if ub <= best[0] + 1e-12:
            return
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & M.elig[w]
            if not E2:
                continue
            if not M.feasible(E2):
                continue
            w2 = wT + mu[w]
            if w2 > best[0] + 1e-12:
                best[0] = w2
            if w2 > 1 + 1e-7:
                found.append((w2, E2))
            rec(q + 1, w2, E2)

    complete = True
    try:
        rec(0, 0.0, allE)
    except Stop:
        complete = False
    found.sort(key=lambda t: -t[0])
    return best[0], found[:collect], nodes[0], complete


def column_generation(M, max_iter=3000, time_limit=1500, verbose=True, log=None):
    cols = M.seed_columns()
    t0 = time.time()
    best_lb = 0.0
    hist = []
    status = 'iter-cap'
    for it in range(max_iter):
        val, mu, x = lp(cols, M.nw)
        W, found, nodes, complete = price(M, mu)
        lb = val / max(1.0, W) if complete else float('nan')
        if complete:
            best_lb = max(best_lb, lb)
        hist.append((it, val, W, complete, nodes, len(cols)))
        if verbose:
            msg = 'iter %d LP %.6f W %.6f complete %s nodes %d LB %.6f bestLB %.6f socp %d cols %d %.0fs' % (
                it, val, W, complete, nodes, lb, best_lb, M.nsocp, len(cols), time.time() - t0)
            print(msg, flush=True)
            if log:
                log.write(msg + '\n')
                log.flush()
        if complete and W <= 1 + 1e-7:
            status = 'converged'
            break
        if not found:
            status = 'no-column'
            break
        new = [M.closure(E) for _, E in found]
        cols = maximal(cols + new)
        if time.time() - t0 > time_limit:
            status = 'time-limit'
            break
    return {'value': val, 'best_lb': best_lb, 'status': status, 'iters': len(hist),
            'socp_calls': M.nsocp, 'time': time.time() - t0, 'hist_tail': hist[-5:],
            'ncols': len(cols)}, cols, mu


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('lib')
    ap.add_argument('idx')
    ap.add_argument('out')
    ap.add_argument('--solver', default='SCS')
    ap.add_argument('--thr', type=float, default=1e-5)
    ap.add_argument('--time', type=float, default=1500)
    a = ap.parse_args()
    rays = library(a.lib)
    B = bases(rays)
    idx = [int(t) for t in a.idx.split(',')]
    alice = [[rays[i] for i in B[b]] for b in idx]
    M = Model(alice, solver=a.solver, thr=a.thr)
    print('lib', a.lib, 'rays', len(rays), 'bases', len(B), 'idx', idx,
          'distinct alice rays', M.npl, 'lines', M.nl, 'words', M.nw, flush=True)
    log = open(a.out + '.log', 'w')
    res, cols, mu = column_generation(M, time_limit=a.time, log=log)
    d_inf = [d for d, ok in M.dist_log if not ok]
    d_fea = [d for d, ok in M.dist_log if ok]
    res.update({'lib': a.lib, 'idx': idx, 'solver': a.solver, 'thr': a.thr,
                'min_dist_infeasible': min(d_inf) if d_inf else None,
                'max_dist_feasible': max(d_fea) if d_fea else None,
                'n_infeasible_socp': len(d_inf), 'n_feasible_socp': len(d_fea),
                'mu_support': int((mu > 1e-9).sum()), 'mu_sum': float(mu.sum()),
                'cols': [hex(c) for c in cols]})
    json.dump(res, open(a.out, 'w'))
    print('RESULT', a.lib, idx, 'value %.6f bestLB %.6f' % (res['value'], res['best_lb']), res['status'],
          'socp', M.nsocp, 'minDistInf', res['min_dist_infeasible'], 'maxDistFea', res['max_dist_feasible'],
          '%.0fs' % res['time'], flush=True)
