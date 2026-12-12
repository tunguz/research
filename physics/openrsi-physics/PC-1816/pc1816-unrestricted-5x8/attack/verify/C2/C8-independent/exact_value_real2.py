#!/usr/bin/env python3
"""Exact-arithmetic certificate of the fractional POVM cover (G = I) of a
real2 Alice configuration (integer rays), e.g. real2 [0,2,8,11,18,20] -> 13.

Upper bound: LP over columns that are exactly feasible POVMs (three
mutually orthogonal special lines; plane a^perp + line along a; two
orthogonal planes), primal solution rationalised and checked exactly.
Lower bound: rational dual mu with sum(mu) = value, and an exact branch and
bound proving mu(T) <= 1 for every POVM-excludable word set T.  Every
infeasibility verdict is certified exactly: rank deficiency (exact integer
rank) or a rational symmetric H with tr H < 0, c^T H c > 0 on every
eligible line and U^T H U positive definite on every eligible plane
(Farkas certificate: then I is not in the cone).  Feasibility verdicts are
exact shortcuts only; anything else is treated as feasible (conservative
for the lower bound) and counted.
"""
import itertools
import json
import sys
from fractions import Fraction as F

import numpy as np

from indep_cover import library, bases, Model, maximal, lp, bits


def int_rays():
    vals = [0, 1, -1, 2, -2]
    out = []
    for v in itertools.product(vals, repeat=3):
        if v == (0, 0, 0):
            continue
        if not any(np.all(np.cross(np.array(v), np.array(r)) == 0) for r in out):
            out.append(v)
    return [np.array(v, dtype=object) for v in out]


def icross(a, b):
    return np.array([a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], dtype=object)


def idot(a, b):
    return sum(x * y for x, y in zip(a, b))


def irank(vecs):
    M = [[F(int(x)) for x in v] for v in vecs]
    r = 0
    ncol = 3
    for c in range(ncol):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


if __name__ == '__main__':
    idx = [int(t) for t in sys.argv[1].split(',')]
    out = sys.argv[2]
    rays = library('real2')
    IR = int_rays()
    assert len(IR) == len(rays)
    for a, b in zip(IR, rays):
        v = np.array([float(t) for t in a])
        assert abs(abs(np.dot(v / np.linalg.norm(v), b.real)) - 1) < 1e-12 and np.allclose(b.imag, 0)
    B = bases(rays)
    alice = [[rays[i] for i in B[b]] for b in idx]
    ialice = [[IR[i] for i in B[b]] for b in idx]
    M = Model(alice, solver='CLARABEL')
    # integer versions of reps, lines, plane bases (same order as M)
    slots = [(x, i) for x in range(M.m) for i in range(3)]
    irep = []
    for p, r in enumerate(M.reps):
        for (x, i) in slots:
            v = np.array([float(t) for t in ialice[x][i]])
            if abs(abs(np.dot(v / np.linalg.norm(v), r.real)) - 1) < 1e-9:
                irep.append(ialice[x][i])
                break
    assert len(irep) == M.npl
    iline = []
    for c in M.lines:
        for r1, r2 in itertools.combinations(irep, 2):
            v = icross(r1, r2)
            vf = np.array([float(t) for t in v])
            if np.linalg.norm(vf) > 0 and abs(abs(np.dot(vf / np.linalg.norm(vf), c.real)) - 1) < 1e-9:
                iline.append(v)
                break
    assert len(iline) == M.nl
    iplane = []
    for r in irep:
        cands = [icross(np.array(e, dtype=object), r) for e in ([1, 0, 0], [0, 1, 0], [0, 0, 1])]
        cands = [c for c in cands if any(t != 0 for t in c)]
        pair = None
        for u, w in itertools.combinations(cands, 2):
            if irank([u, w]) == 2:
                pair = (u, w)
                break
        iplane.append(pair)
    # exact incidence re-check of kill sets
    for g in range(M.nl):
        for (x, i) in slots:
            assert (idot(iline[g], ialice[x][i]) == 0) == ((x, i) in M.Z[g])

    # ---- exact feasibility verdicts ----
    import cvxpy as cp
    stats = {'rank_infeasible': 0, 'H_certified': 0, 'shortcut_feasible': 0, 'unknown_treated_feasible': 0}
    cache = {}

    def exact_shortcut(L, P):
        for p in P:
            for l in L:
                if np.all(icross(iline[l], irep[p]) == 0):
                    return True
        for p, q in itertools.combinations(P, 2):
            if idot(irep[p], irep[q]) == 0:
                return True
        for a, b, c in itertools.combinations(L, 3):
            if idot(iline[a], iline[b]) == 0 and idot(iline[a], iline[c]) == 0 and idot(iline[b], iline[c]) == 0:
                return True
        return False

    def H_cert(L, P):
        H = cp.Variable((3, 3), symmetric=True)
        d = cp.Variable()
        cons = [cp.trace(H) == -1, d <= 1]
        for l in L:
            c = np.array([float(t) for t in iline[l]])
            cons.append(c @ H @ c >= d)
        for p in P:
            U = np.array([[float(t) for t in iplane[p][0]], [float(t) for t in iplane[p][1]]]).T
            cons.append(U.T @ H @ U - d * np.eye(2) >> 0)
        prob = cp.Problem(cp.Maximize(d), cons)
        prob.solve(solver=cp.CLARABEL)
        if H.value is None or d.value is None or d.value <= 0:
            return None
        for den in (10 ** 4, 10 ** 6, 10 ** 8):
            Hq = [[F(H.value[i, j]).limit_denominator(den) for j in range(3)] for i in range(3)]
            Hq = [[(Hq[i][j] + Hq[j][i]) / 2 for j in range(3)] for i in range(3)]
            if Hq[0][0] + Hq[1][1] + Hq[2][2] >= 0:
                continue
            ok = True
            for l in L:
                c = iline[l]
                if sum(F(int(c[i])) * Hq[i][j] * F(int(c[j])) for i in range(3) for j in range(3)) <= 0:
                    ok = False
                    break
            if ok:
                for p in P:
                    u, w = iplane[p]
                    q = lambda s, t: sum(F(int(s[i])) * Hq[i][j] * F(int(t[j])) for i in range(3) for j in range(3))
                    A, Bq, C = q(u, u), q(u, w), q(w, w)
                    if not (A > 0 and A * C - Bq * Bq > 0):
                        ok = False
                        break
            if ok:
                return [[str(t) for t in row] for row in Hq]
        return None

    certs = {}

    def feasible(E):
        if E in cache:
            return cache[E]
        G = [g for g in range(M.ng) if (E >> g) & 1]
        L = [g for g in G if g < M.nl]
        P = [g - M.nl for g in G if g >= M.nl]
        vecs = [iline[l] for l in L] + [v for p in P for v in iplane[p]]
        if not vecs or irank(vecs) < 3:
            stats['rank_infeasible'] += 1
            cache[E] = False
            return False
        if exact_shortcut(L, P):
            stats['shortcut_feasible'] += 1
            cache[E] = True
            return True
        h = H_cert(L, P)
        if h is not None:
            stats['H_certified'] += 1
            certs[hex(E)] = h
            cache[E] = False
            return False
        stats['unknown_treated_feasible'] += 1
        cache[E] = True
        return True

    # ---- LP over exactly feasible seed columns ----
    cols = M.seed_columns()
    val, mu, x = lp(cols, M.nw)
    # rationalise
    xq = [F(t).limit_denominator(1000) for t in x]
    muq = [F(t).limit_denominator(1000) for t in mu]
    cover_ok = all(sum(xq[j] for j, m in enumerate(cols) if (m >> w) & 1) >= 1 for w in range(M.nw)) and all(t >= 0 for t in xq)
    primal = sum(xq)
    dual = sum(muq)
    dual_cols_ok = all(sum(muq[w] for w in bits(m)) <= 1 for m in cols)
    print('LP float', val, 'primal rational', primal, 'cover ok', cover_ok, 'dual rational', dual, 'dual<=1 on seed cols', dual_cols_ok, flush=True)

    # ---- exact branch and bound for max mu(T) over excludable T ----
    words = [w for w in sorted(range(M.nw), key=lambda w: -muq[w]) if muq[w] > 0]
    best = [F(0)]
    nodes = [0]

    def rec(pos, wT, E):
        nodes[0] += 1
        ub = wT + sum(muq[words[q]] for q in range(pos, len(words)) if M.elig[words[q]] & E)
        if ub <= best[0]:
            return
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & M.elig[w]
            if not E2 or not feasible(E2):
                continue
            w2 = wT + muq[w]
            if w2 > best[0]:
                best[0] = w2
            rec(q + 1, w2, E2)

    rec(0, F(0), (1 << M.ng) - 1)
    Wq = best[0]
    lbq = dual / max(F(1), Wq)
    res = {'lib': 'real2', 'idx': idx, 'upper_bound_exact': str(primal) if cover_ok else None,
           'dual_sum': str(dual), 'W_exact_max_mu_over_excludable': str(Wq), 'lower_bound': str(lbq),
           'lower_bound_exact': stats['unknown_treated_feasible'] == 0, 'stats': stats, 'nodes': nodes[0],
           'mu_support': [[int(w), str(muq[w])] for w in words], 'H_certificates': certs}
    json.dump(res, open(out, 'w'), indent=1)
    print('RESULT', idx, 'UB', res['upper_bound_exact'], 'LB', str(lbq), 'W', str(Wq), stats, 'nodes', nodes[0], flush=True)
