#!/usr/bin/env python3
"""N1 audit, primal-side sanity check (NUMERICAL, informational).

For a sample of certificates and a few states G (I/3 and random density
matrices of rank 3, 2 and 1), test by SDP (cvxpy + Clarabel) whether G lies in
K(w) = sum_x PSD(a_{x,w_x}^perp) for each certificate word w (i.e. whether a
single Bob POVM can exclude w at G).  A valid certificate forces at least one
certificate word to be infeasible at every G.  Also checks that configurations
known to carry games (Cabello e57 [0,10,13,18,21], u12 [0,19,25,47,53], real
analogue real2 [0,22,23,24,25]) are NOT among the certified ones.
Output: primal_sanity.json
"""
import json
import os
import random
import sys

import numpy as np

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
AN = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
import indep_check as IC  # noqa: E402
import cvxpy as cp  # noqa: E402


def plane(a):
    a = a / np.linalg.norm(a)
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def in_K(G, Us):
    """max t s.t. G = sum_x U_x Y_x U_x^dag with Y_x - t I_2 >= 0, t <= 1.
    t* >= 0 (up to tolerance) iff G in K(w); t* < 0 means G not in K(w).
    (Fixed formulation: the first version maximized t with G - tI in K, which is
    vacuous because 0 lies in K.)"""
    Ys = [cp.Variable((2, 2), hermitian=True) for _ in Us]
    t = cp.Variable()
    expr = sum(U @ Y @ U.conj().T for U, Y in zip(Us, Ys))
    cons = [Y - t * np.eye(2) >> 0 for Y in Ys] + [expr == G, t <= 1]
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.status, (float(t.value) if t.value is not None else None)


def rand_rho(rank, rng):
    A = rng.normal(size=(3, rank)) + 1j * rng.normal(size=(3, rank))
    G = A @ A.conj().T
    return G / np.trace(G).real


def main():
    data = json.load(open(os.path.join(AN, 'results/wcerts.json')))
    certs = data['certificates']
    keys = set((c['lib'], tuple(c['idx'])) for c in certs)
    known = [('e57', (0, 10, 13, 18, 21)), ('u12', (0, 19, 25, 47, 53)), ('real2', (0, 22, 23, 24, 25))]
    res = {'known_game_configs_certified': {'%s %s' % k: (k in keys) for k in known}}
    libs = {}
    for lib in ('e57', 'gauss2', 'real2', 'u12'):
        R, B = IC.build_library(lib)
        libs[lib] = ([np.array([IC.tocomplex(x) for x in r]) for r in R], B)
    rng = np.random.default_rng(7)
    pyr = random.Random(7)
    sample = [k for k in pyr.sample(range(len(certs)), 40) if len(certs[k]['words']) <= 24]
    out = []
    viol = 0
    for k in sample:
        c = certs[k]
        R, B = libs[c['lib']]
        Gs = [('I/3', np.eye(3) / 3)] + [('rank%d' % r, rand_rho(r, rng)) for r in (3, 2, 1)]
        rec = {'lib': c['lib'], 'idx': c['idx'], 'nwords': len(c['words']), 'per_G': {}}
        for name, G in Gs:
            worst = np.inf
            for w in c['words']:
                Us = [plane(R[B[b][w[x]]]) for x, b in enumerate(c['idx'])]
                st, t = in_K(G, Us)
                worst = min(worst, t if t is not None else -np.inf)
            rec['per_G'][name] = {'min_over_words_margin': worst}
            if not (worst < -1e-7):
                viol += 1
        out.append(rec)
    res['sample'] = out
    res['n_sample'] = len(out)
    res['n_G_tests'] = 4 * len(out)
    res['n_G_with_all_cert_words_excludable'] = viol
    json.dump(res, open(os.path.join(HERE, 'primal_sanity.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'sample'}, indent=1))
    for r in out[:8]:
        print(r['lib'], r['idx'], r['nwords'], {g: round(v['min_over_words_margin'], 4) for g, v in r['per_G'].items()})


if __name__ == '__main__':
    main()
