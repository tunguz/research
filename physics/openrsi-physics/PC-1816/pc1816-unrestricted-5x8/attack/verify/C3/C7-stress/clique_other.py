#!/usr/bin/env python3
"""For another seven-basis Fourier orbit (std + diag(zeta^e)F, e in S), search
greedily (randomised) for k words that are pairwise NOT jointly excludable by
any Bob POVM at G = I; certify each pair exactly (Farkas Y in Q(omega)).
A certified k-clique proves >= k Bob settings (and fractional cover >= k).
Usage: clique_other.py 'e1|e2|...' seconds seed
"""
import itertools
import json
import random
import sys
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog

from exact_cover import ONE, ZERO, OMEGA, ZETA, add, mul, conj, neg, ip, zpow
import geom as G0          # helpers only (cross_conj, parallel, vnum)
from feas import outer_params, G_params
import exact_clique_cert as X


def build(S):
    al = [[(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]]
    for e in S:
        B = []
        for j in range(3):
            wj = (1, 0)
            for _ in range(j):
                wj = mul(wj, OMEGA)
            B.append((zpow(ZETA, e[0]), mul(zpow(ZETA, e[1]), wj), mul(zpow(ZETA, e[2]), mul(wj, wj))))
        al.append(B)
    for B in al:
        for u, v in itertools.combinations(B, 2):
            assert ip(u, v) == ZERO
    return al


def main():
    S = [tuple(int(c) for c in s) for s in sys.argv[1].split('|')]
    secs = float(sys.argv[2]); seed = int(sys.argv[3])
    al = build(S)
    m = len(al)
    slots = [(x, o) for x in range(m) for o in range(3)]
    rays = [al[x][o] for x, o in slots]
    for u, v in itertools.combinations(rays, 2):
        assert not G0.parallel(u, v)
    lines = []
    for u, v in itertools.combinations(rays, 2):
        s = G0.cross_conj(u, v)
        if all(z == ZERO for z in s):
            continue
        if not any(G0.parallel(s, t) for t in lines):
            lines.append(s)
    Z = [frozenset(i for i, r in enumerate(rays) if ip(s, r) == ZERO) for s in lines]
    LN = [G0.vnum(s) / np.linalg.norm(G0.vnum(s)) for s in lines]
    RN = [G0.vnum(r) / np.linalg.norm(G0.vnum(r)) for r in rays]
    words = list(itertools.product(range(3), repeat=m))
    WS = [frozenset(3 * x + w[x] for x in range(m)) for w in words]

    def elig(u, v):
        Ls = [k for k in range(len(lines)) if (Z[k] & WS[u]) and (Z[k] & WS[v])]
        return Ls, sorted(WS[u] & WS[v])

    def feasible(u, v):
        Ls, Ps = elig(u, v)
        if not Ps:
            if not Ls:
                return False
            A = np.array([outer_params(LN[k]) for k in Ls]).T
            return linprog(np.zeros(len(Ls)), A_eq=A, b_eq=G_params(np.eye(3)), bounds=(0, None), method='highs').status == 0
        import cvxpy as cp
        cons = []; expr = 0
        if Ls:
            c = cp.Variable(len(Ls), nonneg=True)
            expr = expr + sum(c[q] * np.outer(LN[k], np.conj(LN[k])) for q, k in enumerate(Ls))
        for p in Ps:
            _, _, vh = np.linalg.svd(np.conj(RN[p])[None, :]); V = np.array([vh[1].conj(), vh[2].conj()]).T
            Xv = cp.Variable((2, 2), hermitian=True); cons.append(Xv >> 0); expr = expr + V @ Xv @ V.conj().T
        cons.append(expr == np.eye(3))
        pr = cp.Problem(cp.Minimize(0), cons); pr.solve(solver=cp.CLARABEL)
        return pr.status in ('optimal', 'optimal_inaccurate')

    def certify(u, v):
        import cvxpy as cp
        Ls, Ps = elig(u, v)
        Y = cp.Variable((3, 3), hermitian=True); t = cp.Variable()
        cons = [cp.real(cp.trace(Y)) == -1, cp.abs(Y) <= 50]
        for k in Ls:
            cons.append(cp.real(np.conj(LN[k]) @ Y @ LN[k]) >= t)
        Vs = []
        for p in Ps:
            _, _, vh = np.linalg.svd(np.conj(RN[p])[None, :]); V = np.array([vh[1].conj(), vh[2].conj()]).T
            cons.append(V.conj().T @ Y @ V - t * np.eye(2) >> 0)
        pr = cp.Problem(cp.Maximize(t), cons); pr.solve(solver=cp.CLARABEL)
        E = X.herm_exact(Y.value)
        tr = E[0][0][0] + E[1][1][0] + E[2][2][0]
        ok = tr < 0 and all(X.quad(E, lines[k]) >= 0 for k in Ls)
        for p in Ps:
            a1, a2 = G0.perp_basis_exact(rays[p])
            m11, m22 = X.quad(E, a1), X.quad(E, a2); m12 = X.form(E, a1, a2)
            ok = ok and m11 >= 0 and m22 >= 0 and m11 * m22 - X.qmul(m12, X.qconj(m12))[0] >= 0
        return ok, float(t.value)

    rng = random.Random(seed)
    t0 = time.time(); best = []; cache = {}
    def inc(u, v):
        k = (min(u, v), max(u, v))
        if k not in cache:
            cache[k] = not feasible(u, v)
        return cache[k]
    while time.time() - t0 < secs:
        cl = []
        cand = list(range(len(words))); rng.shuffle(cand)
        for w in cand[:400]:
            if all(inc(w, c) for c in cl):
                cl.append(w)
        if len(cl) > len(best):
            best = cl
            print('clique size', len(best), '%.0fs' % (time.time() - t0), flush=True)
    res = {'S': sys.argv[1], 'clique_words': [words[w] for w in best], 'size': len(best), 'pair_tests': len(cache)}
    cert = [certify(u, v) for u, v in itertools.combinations(best, 2)]
    res['all_pairs_certified_exact'] = all(c[0] for c in cert)
    res['min_margin'] = min(c[1] for c in cert) if cert else None
    print(json.dumps(res), flush=True)
    json.dump(res, open('clique_other_%s.json' % sys.argv[1].replace('|', '-'), 'w'), indent=1)


if __name__ == '__main__':
    main()
