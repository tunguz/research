#!/usr/bin/env python3
"""Numerical (cvxpy/Clarabel) primal cross-check of claim E1-W, written
independently of core.py / wset.py / povm_check.py.

C(w) = sum_{a in w} PSD(a^perp) (single-word excludability cone; the special
lines hitting w lie in these planes).  P_w = sum_x (I - a_x a_x^dag/|a_x|^2) is an
interior point.  s*(G, w) = min s such that G + s P_w in C(w); w excludable at G
iff s* <= 0.  Exact dual bound from cert_W: s* >= -Tr(H_w G) / Tr(H_w P_w).

Tests (labels: numerical):
 1. G = I/3: s* for all 729 words (expect <= ~0; tight words ~0).
 2. random trace-1 PSD G (Haar-random pure two-qutrit states, Schmidt weights from
    Dirichlet / random unitary rotations): max over the 18 orbit-0 words of s* > 0
    (some word not excludable) and s* >= dual bound.
 3. G = I/3 + eps Z (eps = 1e-2, 1e-3, random traceless Z): same.
"""
import itertools
import json
import os

import numpy as np
import cvxpy as cp

E1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
OUT = os.path.dirname(os.path.abspath(__file__))
dW = json.load(open(os.path.join(E1, 'cert_W.json')))
zeta = np.exp(1j * np.pi / 3)
rays = [np.array([zeta ** k for k in r]) / np.sqrt(3) for B in dW['bases'] for r in B]


def perp_basis(a):
    # orthonormal basis of a^perp via SVD
    u, s, vh = np.linalg.svd(a.reshape(1, 3).conj())
    return vh[1:].conj().T          # columns span {v : a^dag v = 0}


PB = [perp_basis(a) for a in rays]
for a, U in zip(rays, PB):
    assert np.allclose(a.conj() @ U, 0) and np.allclose(U.conj().T @ U, np.eye(2))


def herm(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    r = 1j * np.sqrt(3)
    return np.array([[h00, x01 + y01 * r, x02 + y02 * r],
                     [x01 - y01 * r, h11, x12 + y12 * r],
                     [x02 - y02 * r, x12 - y12 * r, h22]], dtype=complex)


tight = [(tuple(t['word']), herm(t['H'])) for t in dW['tight']]


def s_star(G, w):
    Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(6)]
    s = cp.Variable()
    Pw = sum(np.eye(3) - np.outer(rays[3 * x + o], rays[3 * x + o].conj()) for x, o in enumerate(w))
    acc = 0
    for x, o in enumerate(w):
        U = PB[3 * x + o]
        acc = acc + U @ Ys[x] @ U.conj().T
    prob = cp.Problem(cp.Minimize(s), [acc == G + s * Pw, s >= -1] + [Y >> 0 for Y in Ys])
    prob.solve(solver=cp.CLARABEL)
    return float(s.value), prob.status, Pw


def rand_G(rng):
    # random pure two-qutrit state -> G = transpose(rho_A)
    psi = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    psi /= np.linalg.norm(psi)
    rho = psi @ psi.conj().T
    return rho.T


def main():
    rng = np.random.default_rng(20261207)
    out = {}
    # 1. G = I/3, all words
    words = list(itertools.product(range(3), repeat=6))
    G0 = np.eye(3) / 3
    ss = []
    for w in words:
        s, st, _ = s_star(G0, w)
        ss.append(s)
    ss = np.array(ss)
    tight_set = set(w for w, _ in tight)
    out['test1_I3'] = {'max_s_star_all_729': float(ss.max()),
                       'n_words_s_star_gt_1e-6': int((ss > 1e-6).sum()),
                       'max_s_star_orbit0': float(max(ss[words.index(w)] for w in tight_set)),
                       'n_words_abs_s_lt_1e-6': int((np.abs(ss) < 1e-6).sum())}
    print('test 1 (G = I/3):', out['test1_I3'], flush=True)
    # 2/3. random G and perturbations of I/3
    recs = []
    cases = [('random_state', rand_G(rng)) for _ in range(20)]
    for eps in (1e-2, 1e-3):
        for _ in range(10):
            Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            Z = Z + Z.conj().T
            Z -= np.trace(Z) / 3 * np.eye(3)
            Z /= np.linalg.norm(Z)
            cases.append(('I3+%g*Z' % eps, np.eye(3) / 3 + eps * Z))
    nviol = 0
    for label, G in cases:
        best = None
        for w, H in tight:
            s, st, Pw = s_star(G, w)
            bound = -np.trace(H @ G).real / np.trace(H @ Pw).real
            if s < bound - 1e-7:
                nviol += 1
            if best is None or s > best[0]:
                best = (s, w, bound, st)
        recs.append({'case': label, 'max_s_star_over_orbit0': best[0], 'word': list(best[1]),
                     'dual_bound_for_that_word': best[2], 'status': best[3],
                     'eigs_G': [float(x) for x in np.linalg.eigvalsh(G)]})
        print(label, 'max s* %.3e (word %s, exact-dual lower bound %.3e)' % (best[0], best[1], best[2]), flush=True)
    out['tests23'] = recs
    out['n_dual_bound_violations'] = nviol
    out['all_cases_some_word_not_excludable'] = all(r['max_s_star_over_orbit0'] > 1e-7 for r in recs)
    print('dual-bound violations:', nviol, ' every case has a non-excludable orbit-0 word:',
          out['all_cases_some_word_not_excludable'])
    json.dump(out, open(os.path.join(OUT, 'numeric_primal.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
