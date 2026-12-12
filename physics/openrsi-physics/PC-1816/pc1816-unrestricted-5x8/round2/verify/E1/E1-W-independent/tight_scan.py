#!/usr/bin/env python3
"""Numerical check of the supporting evidence 'only the orbits of (0,...,0) and
(0,0,0,1,0,0) are tight at I/3'.  Word w is tight at I iff some nonzero H with
Tr H = 0 is PSD on all six planes of w (I on the boundary of C({w})).  For every
one of the 729 words: maximize Re Tr(H Z) over {H : Tr H = 0, ||H||_F <= 1,
H PSD on the planes} for Z and -Z (two random Z); value > 1e-6 => tight.
Steered convention (planes conj(u)-perp).  Solver Clarabel via cvxpy."""
import json
import os
import sys
import time
import itertools

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import cvxpy as cp

CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved/cert_W.json'
HERE = os.path.dirname(os.path.abspath(__file__))
zeta = np.exp(2j * np.pi / 6)
U = [[np.array([zeta ** e for e in v]) / np.sqrt(3) for v in B] for B in json.load(open(CERT))['bases']]


def onb(a):
    P = np.eye(3) - np.outer(a, a.conj()) / np.vdot(a, a).real
    w, V = np.linalg.eigh(P)
    return V[:, 1:]


def main():
    rng = np.random.default_rng(7)
    Zs = []
    for _ in range(2):
        X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        Z = (X + X.conj().T) / 2
        Zs += [Z, -Z]
    t0 = time.time()
    out = {}
    # primal depth: t*(X) = max{t <= 10 : I + t X in C({w})}; tight at I iff some
    # direction gives t* = 0 (dual H with Tr(H X) < 0).  Well-posed (t = 0 feasible).
    nfail = 0
    for n, w in enumerate(itertools.product(range(3), repeat=6)):
        Xp = cp.Parameter((3, 3), hermitian=True)
        t = cp.Variable()
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(6)]
        S = 0
        cons = [t <= 10]
        for k in range(6):
            B = onb(U[k][w[k]].conj())
            S = S + B @ Ys[k] @ B.conj().T
            cons.append(Ys[k] >> 0)
        cons.append(np.eye(3) + t * Xp == S)
        pr = cp.Problem(cp.Maximize(t), cons)
        vals = []
        for Z in Zs:
            Xp.value = Z
            v = None
            for solver in ('CLARABEL', 'SCS'):
                try:
                    pr.solve(solver=solver)
                    if pr.status in ('optimal', 'optimal_inaccurate'):
                        v = float(pr.value)
                        break
                except Exception:
                    pass
            if v is None:
                nfail += 1
            vals.append(v)
        out[''.join(map(str, w))] = vals
        if n % 100 == 0:
            print(n, w, vals, '%.0fs' % (time.time() - t0), flush=True)
    tight = sorted(k for k, v in out.items() if min(x for x in v if x is not None) < 1e-5)
    lines = json.load(open(os.path.join(HERE, 'lines_and_orbit.json')))
    orb1 = {''.join(map(str, w)) for w in lines['orbit_000100']}
    orb0 = {''.join(map(str, t['word'])) for t in json.load(open(CERT))['tight']}
    res = {'n_tight': len(tight), 'tight_words': tight,
           'tight_equals_orbit0_union_orbit000100': set(tight) == (orb0 | orb1),
           'smallest_nontight_depth': min((min(x for x in v if x is not None) for k, v in out.items() if k not in tight), default=None), 'solver_failures': nfail,
           'largest_tight_depth': max((min(x for x in v if x is not None) for k, v in out.items() if k in tight), default=None),
           'seconds': time.time() - t0, 'values': out}
    json.dump(res, open(os.path.join(HERE, 'tight_scan.json'), 'w'), indent=1)
    print('tight words:', len(tight), '; equal to orbit(000000) u orbit(000100):',
          res['tight_equals_orbit0_union_orbit000100'], '; largest tight depth', res['largest_tight_depth'],
          '; smallest non-tight depth', res['smallest_nontight_depth'], '; failures', nfail, '%.0fs' % res['seconds'])


if __name__ == '__main__':
    main()
