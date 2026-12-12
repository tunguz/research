#!/usr/bin/env python3
"""Extra adversarial checks for claim C3 (independent of track code except data files).

 1. Equivalence lemma used for coverage: for random signed permutations L, R and every
    seed M, config(L M R) == L . config(M) as sets of bases (so W-emptiness transfers
    from one class representative to every member of its double coset).
 2. Real-H-vs-complex-G lemma, numerically: for random COMPLEX PSD F with F a = 0
    (a a real ray of a certificate word), tr(F H) >= 0 (up to rounding).
 3. Primal SDP (numerical, cvxpy/Clarabel), independent of the dual certificates:
    for a sample of seeds, the system  G >= 0, tr G = 1, G in sum_x PSD(a_{x,w_x}^perp)
    for ALL 3^m words (complex Hermitian G and blocks) is infeasible; control: the real
    analogue and Cabello-free check that the same code finds G = I/3 feasible there.
"""
import itertools
import json
import os
import sys
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep_check import SP, config, bases_set, transform, FAM  # noqa: E402

OUT = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(7)
res = {}

seeds = json.load(open(os.path.join(FAM, 'data', 'seeds_real120.json')))
certs = json.load(open(os.path.join(FAM, 'data', 'wcert_cfg_real_S5_W.json')))

# 1. equivalence lemma
bad = 0
tests = 0
for s in seeds:
    M = np.array(s['int_matrix'], dtype=np.int64)
    base = config(M.tolist())
    for _ in range(10):
        L = SP[rng.integers(48)]
        R = SP[rng.integers(48)]
        lhs = bases_set(config((L @ M @ R).tolist()))
        rhs = bases_set([[transform(L.tolist(), v) for v in B] for B in base])
        tests += 1
        bad += (lhs != rhs)
res['equivalence_lemma_tests'] = tests
res['equivalence_lemma_failures'] = int(bad)
print('equivalence lemma: tests', tests, 'failures', bad)

# 2. complex F vs real H
minval = np.inf
for name in sorted(certs)[:40]:
    c = certs[name]
    ib = c['int_bases']
    for w, H in zip(c['words'], c['H']):
        Hf = np.array([[float(Fraction(z)) for z in row] for row in H])
        for x, o in enumerate(w):
            a = np.array(ib[x][o], dtype=float)
            a /= np.linalg.norm(a)
            P = np.eye(3) - np.outer(a, a)
            for _ in range(5):
                Z = rng.normal(size=(3, 2)) + 1j * rng.normal(size=(3, 2))
                Z = P @ Z
                F = Z @ Z.conj().T
                F /= np.trace(F).real
                val = np.trace(F @ Hf).real
                scale = np.abs(Hf).max()
                minval = min(minval, val / scale)
res['complex_F_min_normalized_trFH'] = float(minval)
print('min tr(F H)/max|H| over random complex F supported on a^perp:', minval)


# 3. primal SDP for a sample of seeds
def plane(a):
    a = np.asarray(a, dtype=float)
    a = a / np.linalg.norm(a)
    _, _, vh = np.linalg.svd(a[None, :])
    return vh[1:].T  # 3x2 real orthonormal basis of a^perp


def primal(bases, fixG=None):
    import cvxpy as cp
    m = len(bases)
    G = cp.Variable((3, 3), hermitian=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    if fixG is not None:
        cons.append(G == fixG)
    planes = [[plane(a) for a in B] for B in bases]
    for w in itertools.product(range(3), repeat=m):
        acc = 0
        for x in range(m):
            Y = cp.Variable((2, 2), hermitian=True)
            cons.append(Y >> 0)
            U = planes[x][w[x]]
            acc = acc + U @ Y @ U.T
        cons.append(acc == G)
    prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.status


sample_idx = sorted(set([1, 2, 3, 4, 5, 10, 50, 100, 150, 200, 223]))
prim = {}
for idx in sample_idx:
    s = seeds[idx]
    st = primal(config(s['int_matrix']))
    prim[f"n{s['n']}_idx{idx}"] = st
    print('primal W feasibility', s['n'], idx, st, flush=True)
ra = config([[1, 2, 2], [2, 1, -2], [2, -2, 1]])
prim['real_analogue_free_G'] = primal(ra)
prim['real_analogue_G=I/3'] = primal(ra, fixG=np.eye(3) / 3)
print('real analogue:', prim['real_analogue_free_G'], prim['real_analogue_G=I/3'])
res['primal_sdp'] = prim
json.dump(res, open(os.path.join(OUT, 'extra_checks_results.json'), 'w'), indent=1)
