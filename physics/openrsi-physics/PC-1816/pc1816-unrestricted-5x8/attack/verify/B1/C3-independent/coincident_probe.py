#!/usr/bin/env python3
"""Numerical probe (own code): are the five distinct-ray-flagged P5 cores realizable when rays may coincide?

Model: G = diag(1, e^t1, e^t2) (|t| <= TMAX), Alice settings = unitaries U_x = expm(iH_x),
edge ((x,i),(y,j)) requires (U_x[:,i])^* G U_y[:,j] = 0.  No distinctness constraint.
Reports best residual per core and the overlap of the pair that the certificate forces parallel.
"""
import json
import sys

import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares

STATE = sys.argv[1]
CERTDIR = sys.argv[2]
OUT = sys.argv[3]
TMAX = float(sys.argv[4]) if len(sys.argv) > 4 else 5.0
NSTART = int(sys.argv[5]) if len(sys.argv) > 5 else 120
CORES = [int(c) for c in sys.argv[6].split(',')] if len(sys.argv) > 6 else [4, 33, 132, 135, 136]
NFEV = int(sys.argv[7]) if len(sys.argv) > 7 else 1500

cores = json.load(open(STATE))['cores']


def herm(p):
    H = np.zeros((3, 3), complex)
    H[0, 0], H[1, 1], H[2, 2] = p[0], p[1], p[2]
    H[0, 1] = p[3] + 1j * p[4]
    H[0, 2] = p[5] + 1j * p[6]
    H[1, 2] = p[7] + 1j * p[8]
    H[1, 0], H[2, 0], H[2, 1] = np.conj(H[0, 1]), np.conj(H[0, 2]), np.conj(H[1, 2])
    return H


def unpack(z, P):
    t = TMAX * np.tanh(z[:2])
    g = np.array([1.0, np.exp(t[0]), np.exp(t[1])])
    Us = [expm(1j * herm(z[2 + 9 * x: 11 + 9 * x])) for x in range(P)]
    return g, Us


def resid(z, edges, P):
    g, Us = unpack(z, P)
    r = []
    for (x, i), (y, j) in edges:
        v = np.conj(Us[x][:, i]) @ (g * Us[y][:, j])
        r += [v.real, v.imag]
    return np.array(r)


def main():
    out = {}
    rng = np.random.default_rng(7)
    for idx in CORES:
        cert = json.load(open(f'{CERTDIR}/P5_core{idx:03d}.json'))
        facts = {f['id']: f for f in cert['facts']}
        pf = facts[cert['contradiction']['fact']]
        pa, pb = tuple(pf['a']), tuple(pf['b'])
        edges = [(tuple(u), tuple(v)) for u, v in cores[idx]]
        P = 5
        best = None
        for s in range(NSTART):
            z0 = rng.normal(size=2 + 9 * P) * np.r_[1.0, 1.0, np.full(9 * P, 2.0)]
            sol = least_squares(resid, z0, args=(edges, P), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=NFEV)
            print('  core', idx, 'start', s, 'cost', float(np.sum(sol.fun ** 2)), flush=True)
            c = float(np.sum(sol.fun ** 2))
            if best is None or c < best[0]:
                g, Us = unpack(sol.x, P)
                ov = abs(np.vdot(Us[pa[0]][:, pa[1]], Us[pb[0]][:, pb[1]]))
                best = (c, g.tolist(), float(ov))
            if best[0] < 1e-26:
                break
        out[idx] = {'best_cost': best[0], 'g': best[1], 'g_ratio': max(best[1]) / min(best[1]),
                    'forced_pair': [pa, pb], 'forced_pair_overlap': best[2], 'starts_used': s + 1,
                    'tmax': TMAX}
        print(idx, out[idx], flush=True)
        json.dump(out, open(OUT, 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
