#!/usr/bin/env python3
"""Independent NUMERICAL lower bound on the fractional POVM cover at G = I
(trace-3 normalisation) for E57 seven-basis orbits (claim N6).  From scratch.

Columns (word sets excludable by one Bob setting at G = I):  T is excludable iff
  I in cone{v v^dag : v a line orthogonal to >= 2 distinct Alice rays, v hitting
  every word of T} + sum{PSD(a^perp) : a a ray contained in every word of T}.
Pricing = max mu(T) over excludable T, solved EXACTLY over an OUTER relaxation:
  * line-only generator sets: LP test  sum c_v vv^dag = I  (+-1e-7 slack, c >= 0);
  * PSD(a^perp) replaced by the polyhedral outer cone {U Y U^dag : Y = s0 I + s.sigma,
    s0 + n_k . s >= 0 for 26 directions n_k}  (contains PSD(a^perp)).
  Both only ENLARGE the feasible family, so U (the exact maximum over the relaxed
  family, found by best-first search over closed sets) is a valid upper bound on
  max mu(T) over truly excludable T, and every Farley value sum(mu)/max(1,U) is a
  valid lower bound on the fractional cover at I (hence on the integer cover).
Search: best-first over closed word sets restricted to supp(mu); a node's children
are closures of E & mask(g) for generators g not compatible with E; the first
feasible popped node is optimal; if a node/time cap is hit, U = top of the heap.
Usage: cover_check.py out.json seconds idx(comma list) [target]
(with target t: pricing stops once the heap top falls below sum(mu)/(t+0.002); the Farley
 value is then > t, a valid lower bound; the run stops when the bound exceeds t)
"""
import heapq
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import linprog  # noqa: E402
import scipy.sparse as sp  # noqa: E402

TOL = 1e-7
PAIRS = [(0, 1), (0, 2), (1, 2)]
PAULI = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])]


def library():
    vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=complex)
        if np.linalg.norm(v) < 1e-9:
            continue
        v = v / np.linalg.norm(v)
        if not any(abs(abs(np.vdot(r, v)) - 1) < 1e-9 for r in rays):
            rays.append(v)
    n = len(rays)
    Gm = np.abs(np.array(rays).conj() @ np.array(rays).T) < 1e-9
    bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) if Gm[i, j]
             for k in range(j + 1, n) if Gm[i, k] and Gm[j, k]]
    return rays, bases


def hvec(M):
    out = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    for i, j in PAIRS:
        out += [M[i, j].real, M[i, j].imag]
    return np.array(out)


def sphere_dirs():
    d = []
    for v in itertools.product((-1, 0, 1), repeat=3):
        if any(v):
            d.append(np.array(v, float) / np.linalg.norm(v))
    return np.array(d)   # 26 directions


class Config:
    def __init__(self, idx):
        rays, bases = library()
        self.al = [[rays[t] for t in bases[b]] for b in idx]
        self.m = len(idx)
        self.words = list(itertools.product(range(3), repeat=self.m))
        nw = len(self.words)
        W = np.array(self.words)
        allr = [self.al[x][o] for x in range(self.m) for o in range(3)]
        distinct = []
        for a in allr:
            if not any(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for b in distinct):
                distinct.append(a)
        self.distinct = distinct
        lines = []
        for a, b in itertools.combinations(distinct, 2):
            c = np.conj(np.cross(a, b))
            n = np.linalg.norm(c)
            if n < 1e-9:
                continue
            c = c / n
            if not any(abs(abs(np.vdot(c, d)) - 1) < 1e-9 for d in lines):
                lines.append(c)
        self.lines = lines
        # orth[x][o] for a vector v
        def hit(v):
            h = np.zeros(nw, bool)
            for x in range(self.m):
                for o in range(3):
                    if abs(np.vdot(self.al[x][o], v)) < TOL:
                        h |= (W[:, x] == o)
            return h

        def contains(a):
            h = np.zeros(nw, bool)
            for x in range(self.m):
                for o in range(3):
                    if abs(abs(np.vdot(self.al[x][o], a)) - 1) < 1e-9:
                        h |= (W[:, x] == o)
            return h
        self.masks = np.array([hit(v) for v in lines] + [contains(a) for a in distinct])   # (G, nw)
        self.nl = len(lines)
        self.Lvec = np.array([hvec(np.outer(v, v.conj())) for v in lines])   # (nl, 9)
        dirs = sphere_dirs()
        self.Pmat = []
        for a in distinct:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            self.Pmat.append(np.array([hvec(U @ P @ U.conj().T) for P in PAULI]).T)   # 9x4
        self.dirs = dirs
        self.Ivec = hvec(np.eye(3))
        self.cache = {}

    def feasible(self, gens):
        key = tuple(gens)
        if key in self.cache:
            return self.cache[key]
        Ls = [g for g in gens if g < self.nl]
        Ps = [g - self.nl for g in gens if g >= self.nl]
        nL, nP = len(Ls), len(Ps)
        nv = nL + 4 * nP
        Aeq = np.zeros((9, nv))
        if nL:
            Aeq[:, :nL] = self.Lvec[Ls].T
        for q, p in enumerate(Ps):
            Aeq[:, nL + 4 * q: nL + 4 * q + 4] = self.Pmat[p]
        # rank precheck (spans C^3 needed): real rank of generator span of hvec >= ... use complex span
        vecs = [self.lines[g] for g in Ls]
        for p in Ps:
            a = self.distinct[p]
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            vecs += [vh[1].conj(), vh[2].conj()]
        if not vecs or np.linalg.matrix_rank(np.array(vecs), tol=1e-8) < 3:
            self.cache[key] = False
            return False
        # inequalities: -s0 - n.s <= 0 for planes; |Aeq z - I| <= eps
        rows = []
        for q in range(nP):
            for n in self.dirs:
                r = np.zeros(nv)
                r[nL + 4 * q] = -1
                r[nL + 4 * q + 1: nL + 4 * q + 4] = -n
                rows.append(r)
        eps = 1e-7
        Aub = np.vstack([Aeq, -Aeq] + ([np.array(rows)] if rows else []))
        bub = np.concatenate([self.Ivec + eps, -self.Ivec + eps, np.zeros(len(rows))])
        bounds = [(0, None)] * nL + [(None, None)] * (4 * nP)
        res = linprog(np.zeros(nv), A_ub=Aub, b_ub=bub, bounds=bounds, method='highs')
        ok = res.status == 0
        self.cache[key] = ok
        return ok


def master(cols, nw):
    A = sp.csr_matrix(np.array(cols, dtype=float).T)
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return res.fun, mu


def price(C, mu, deadline, max_nodes=2000000, want=50, tau=1 + 1e-9):
    S = np.where(mu > 1e-12)[0]
    muS = mu[S]
    M = C.masks[:, S]                    # (G, s)
    keep = np.where(M.any(axis=1))[0]
    M = M[keep]
    notM = ~M

    def closure(E):
        compat = ~(notM & E).any(axis=1)
        if compat.any():
            return M[compat].all(axis=0) & True, compat
        return np.ones(len(S), bool), compat

    E0, c0 = closure(np.ones(len(S), bool))
    heap = [(-float(muS @ E0), 0, E0.tobytes())]
    seen = {E0.tobytes()}
    cnt = 1
    found = []
    U = None
    nodes = 0
    exact = False
    while True:
        if not heap:
            if U is None:
                U = 0.0
            exact = True
            break
        if time.time() > deadline or nodes >= max_nodes:
            if U is None:
                U = -heap[0][0]
                exact = False
            else:
                exact = True
            break
        negw, _, key = heapq.heappop(heap)
        w = -negw
        if w <= max(1 + 1e-9, tau):
            if U is None:
                U = w
            exact = True
            break
        E = np.frombuffer(key, dtype=bool).copy()
        nodes += 1
        compat = ~(notM & E).any(axis=1)
        gens = sorted(int(keep[g]) for g in np.where(compat)[0])
        if gens and C.feasible(gens):
            if U is None:
                U = w
            found.append((w, gens))
            if len(found) >= want:
                exact = True
                break
            continue
        for g in np.where(~compat)[0]:
            E2 = E & M[g]
            if not E2.any():
                continue
            cl, _ = closure(E2)
            k2 = cl.tobytes()
            if k2 in seen:
                continue
            seen.add(k2)
            cnt += 1
            heapq.heappush(heap, (-float(muS @ cl), cnt, k2))
    return U, found, nodes, exact


def run(idx, secs, outp):
    t0 = time.time()
    C = Config(idx)
    nw = len(C.words)
    cols = [np.eye(nw, dtype=bool)[i] for i in range(nw)]
    L = C.lines
    for i in range(C.nl):
        for j in range(i + 1, C.nl):
            if abs(np.vdot(L[i], L[j])) > 1e-9:
                continue
            for k in range(j + 1, C.nl):
                if abs(np.vdot(L[i], L[k])) < 1e-9 and abs(np.vdot(L[j], L[k])) < 1e-9:
                    col = C.masks[i] & C.masks[j] & C.masks[k]
                    if col.any():
                        cols.append(col)
    nP = len(C.distinct)
    for p in range(nP):
        g = C.nl + p
        for l in range(C.nl):
            if C.feasible(sorted([l, g])):
                col = C.masks[l] & C.masks[g]
                if col.any():
                    cols.append(col)
        for q in range(p + 1, nP):
            if C.feasible([g, C.nl + q]):
                col = C.masks[g] & C.masks[C.nl + q]
                if col.any():
                    cols.append(col)
    # warm start: greedy maximal feasible sets grown from random start words (columns only shape mu;
    # the validity of every Farley bound rests on the pricing alone)
    rng = np.random.default_rng(1)
    tw = time.time()
    for start in rng.permutation(nw)[:WARM]:
        comp = C.masks[:, start].copy()
        fails = 0
        for w in rng.permutation(nw):
            if fails >= 25:
                break
            c2 = comp & C.masks[:, w]
            if (c2 == comp).all():
                continue
            if c2.any() and C.feasible([int(g) for g in np.where(c2)[0]]):
                comp = c2
                fails = 0
            else:
                fails += 1
        col = C.masks[comp].all(axis=0)
        cols.append(col)
    print('warm columns done %.1fs' % (time.time() - tw), flush=True)
    print('initial columns', len(cols), 'lines', C.nl, 'planes', len(C.distinct), flush=True)
    hist = []
    best_lb = 0.0
    it = 0
    res = {}
    while time.time() - t0 < secs:
        val, mu = master(cols, nw)
        dl = min(t0 + secs, time.time() + 240)
        tau = float(mu.sum()) / (TARGET + 0.002) if TARGET else 1 + 1e-9
        U, found, nodes, exact = price(C, mu, dl, tau=tau)
        lb = float(mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'lp': float(val), 'U': float(U), 'exact': exact, 'farley': lb, 'best_lb': best_lb,
               'nodes': nodes, 'ncols': len(cols), 'nfound': len(found), 't': round(time.time() - t0, 1)}
        hist.append(rec)
        print(json.dumps(rec), flush=True)
        conv = U <= 1 + 1e-7
        res = {'idx': idx, 'n_lines': C.nl, 'n_planes': len(C.distinct), 'best_farley_lb': best_lb,
               'converged': conv, 'lp_last': float(val), 'hist': hist, 'label': 'numerical (outer-relaxed pricing)'}
        json.dump(res, open(outp, 'w'), indent=1)
        if TARGET and lb > TARGET:
            res['target_reached'] = True
            res['mu_at_target'] = [float(x) for x in mu]
            res['U_at_target'] = float(U)
            json.dump(res, open(outp, 'w'), indent=1)
            break
        if conv:
            res['relaxed_fractional_cover'] = float(val)
            res['best_farley_lb'] = max(best_lb, float(val))
            json.dump(res, open(outp, 'w'), indent=1)
            break
        for w, gens in found:
            col = C.masks[gens].all(axis=0)
            cols.append(col)
        it += 1
    return res


TARGET = None
WARM = int(os.environ.get('WARM', '0'))
if __name__ == '__main__':
    outp, secs = sys.argv[1], float(sys.argv[2])
    TARGET = float(sys.argv[4]) if len(sys.argv) > 4 else None
    for spec in sys.argv[3].split(';'):
        idx = [int(t) for t in spec.split(',')]
        o = outp.replace('.json', '_%s.json' % '-'.join(map(str, idx)))
        print('ORBIT', idx, flush=True)
        r = run(idx, secs, o)
        print('FINAL', json.dumps({k: v for k, v in r.items() if k not in ('hist', 'mu_at_target')}), flush=True)
