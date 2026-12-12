#!/usr/bin/env python3
"""Numerical cross-check (NOT a proof) of the three cores that the extended closure certifies
with coincident rays allowed (new181, new193, new399), against controls that need distinct rays.

Model: K = diag(1, e^u, e^v) with |u|, |v| <= UMAX; each setting x is a unitary U_x = expm(A - A^H);
steered vectors s_{x,i} = K^{-1/2} U_x e_i (so s^H K s' = delta within a setting, rays may
coincide across settings).  Residual: normalized s_a^H s_b over the core's edges.  scipy
least_squares from random starts; reports the least squared residual found.
Usage: python -B numcheck_extra.py STARTS
"""
import json
import os
import sys

import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
STATE = os.path.normpath(os.path.join(HERE, '../../../state/cegar5x8/results/state.json'))
UMAX = 6.0


def make_fun(edges, P):
    def vecs(z):
        u, v = z[0], z[1]
        kinvh = np.array([1.0, np.exp(-u / 2), np.exp(-v / 2)])
        S = {}
        for x in range(P):
            w = z[2 + 18 * x: 2 + 18 * (x + 1)]
            A = (w[:9] + 1j * w[9:]).reshape(3, 3)
            U = expm(A - A.conj().T)
            for i in range(3):
                S[(x, i)] = kinvh * U[:, i]
        return S

    def f(z):
        S = vecs(z)
        out = []
        for a, b in edges:
            sa, sb = S[tuple(a)], S[tuple(b)]
            ip = np.vdot(sa, sb) / (np.linalg.norm(sa) * np.linalg.norm(sb))
            out += [ip.real, ip.imag]
        return np.array(out)
    return f


def main():
    starts = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    st = json.load(open(STATE))
    labels = {'control_new5': 5, 'new399': 399, 'new181': 181, 'new193': 193}
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 75.0
    import time
    res = {}
    for lab, k in labels.items():
        C = st['cores'][k]
        f = make_fun(C, 5)
        rng = np.random.default_rng(1000 + k)
        lo = np.r_[-UMAX, -UMAX, -np.inf * np.ones(90)]
        hi = np.r_[UMAX, UMAX, np.inf * np.ones(90)]
        best = np.inf
        t0 = time.time()
        done = 0
        for s in range(starts):
            if time.time() - t0 > budget:
                break
            done += 1
            z0 = np.r_[rng.uniform(-UMAX, UMAX, 2), rng.normal(size=90)]
            r = least_squares(f, z0, bounds=(lo, hi), max_nfev=150, xtol=1e-14, ftol=1e-14, gtol=1e-14)
            best = min(best, 2 * r.cost)
        res[lab] = {'core_index': k, 'n_edges': len(C), 'least_sq_residual': best, 'starts_done': done,
                    'time_s': time.time() - t0}
        print(lab, res[lab], flush=True)
    json.dump({'UMAX': UMAX, 'results': res}, open(os.path.join(HERE, 'results', 'numcheck_extra.json'), 'w'),
              indent=1)


if __name__ == '__main__':
    main()
