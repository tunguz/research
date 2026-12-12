#!/usr/bin/env python3
"""Numerical cross-check (own cvxpy formulation, not povm_check.Cone) of the
P435 pair graph at G = I.  For a word set T: lambda*(T) = max lambda s.t.
sum_lines c_g u_g u_g^dag + sum_planes B X_g B^dag >= lambda I, total trace 3,
c >= 0, X_g PSD (eligible generators of T only).  I is in cone(E(T)) iff
lambda* = 1.  Expected: certified sets (incompatible pairs, heavy triples)
have lambda* < 1; also reports lambda* for the 693 compatible pairs.
Generators come from indep_check.build (exact), converted to floats."""
import itertools
import json
import os
import random
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np            # noqa: E402
import cvxpy as cp            # noqa: E402
import indep_check as IC      # noqa: E402

OUT = os.path.dirname(os.path.abspath(__file__))
zeta = np.exp(1j * np.pi / 3)


def tofloat(p):
    return p[0] + p[1] * zeta


def main():
    t0 = time.time()
    d = json.load(open(os.path.join(IC.D, 'cert_P435.json')))
    rays, lab, gens, _ = IC.build(d['bases'])
    fl = []
    for kind, v, inc in gens:
        if kind == 'L':
            u = np.array([tofloat(x) for x in v])
            fl.append(('L', u / np.linalg.norm(u)))
        else:
            B = np.array([[tofloat(x) for x in b] for b in v]).T      # 3 x 2
            Q, _ = np.linalg.qr(B)
            fl.append(('P', Q))
    S = [tuple(w) for w in d['test_set']]
    wts = d['weights']
    listed = set(map(tuple, d['incompatible_pairs']))

    def lam(T):
        E = IC.eligible([S[i] for i in T], gens)
        idx = [g for g in range(len(gens)) if (E >> g) & 1]
        if not idx:
            return 0.0, 0
        terms = []
        cons = []
        for g in idx:
            if fl[g][0] == 'L':
                c = cp.Variable(nonneg=True)
                u = fl[g][1]
                terms.append(c * np.outer(u, u.conj()))
            else:
                X = cp.Variable((2, 2), hermitian=True)
                cons.append(X >> 0)
                Q = fl[g][1]
                terms.append(Q @ X @ Q.conj().T)
        M = sum(terms)
        l = cp.Variable()
        cons += [M - l * np.eye(3) >> 0, cp.real(cp.trace(M)) == 3]
        prob = cp.Problem(cp.Maximize(l), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            prob.solve(solver=cp.SCS, eps=1e-8)
        return float(l.value), len(idx)

    rnd = random.Random(7)
    n = len(S)
    compat = [p for p in itertools.combinations(range(n), 2) if p not in listed]
    nbr = {i: set() for i in range(n)}
    for i, j in compat:
        nbr[i].add(j)
        nbr[j].add(i)
    heavy = []
    for i, j, k in itertools.combinations(range(n), 3):
        if j in nbr[i] and k in nbr[i] and k in nbr[j]:
            w = wts[i] + wts[j] + wts[k]
            if w > 24 and all(w - x <= 24 for x in (wts[i], wts[j], wts[k])):
                heavy.append((i, j, k))
    sample_incomp = rnd.sample(sorted(listed), 300)
    out = {'heavy_minimal_triples': [], 'incompatible_sample': [], 'compatible_pairs': []}
    for name, sets in (('heavy_minimal_triples', heavy), ('incompatible_sample', sample_incomp),
                       ('compatible_pairs', compat)):
        vals = []
        for T in sets:
            l, ne = lam(T)
            vals.append(l)
        vals = np.array(vals)
        out[name] = {'n': len(sets), 'max_lambda': float(vals.max()), 'min_lambda': float(vals.min()),
                     'n_feasible_(lambda>1-1e-6)': int((vals > 1 - 1e-6).sum()),
                     'n_clearly_infeasible_(lambda<0.999)': int((vals < 0.999).sum())}
        print(name, out[name], round(time.time() - t0, 1), flush=True)
    json.dump(out, open(os.path.join(OUT, 'sdp_crosscheck.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
