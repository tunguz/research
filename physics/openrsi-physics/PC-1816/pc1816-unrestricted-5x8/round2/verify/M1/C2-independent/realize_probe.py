#!/usr/bin/env python3
"""Numerical context (NOT a proof): how close can each witness cover graph come to a realization?

Parametrization (own code): K^-1 = G = diag(1, e^s1, e^s2) with |s_i| <= S (WLOG diagonal by a global
unitary); setting x has unitary U_x (QR of a free complex matrix), steered vectors X_a = G^(1/2) U_x[:,a]
(K-orthonormal).  Residual of an edge (u, v): |u^* v| / (|u| |v|).  scipy least_squares (trf, box on s)
from random starts; report the best sum of squared residuals for S = 2, 4, 7 and where s ends up.
A full cover can never be realized at an admissible state (it would be a game with product < 45 in the
steered model), so the interest is only whether the residual infimum is approached as G degenerates.
Usage: realize_probe.py seconds_per_graph.  Writes realize_probe.json.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
GRAPHS = [('sat_witness_P5B3_d.json', 0), ('sat_witness_P5B3_d.json', 1), ('sat_witness_P5B8_d.json', 0),
          ('sat_witness_P5B8_d.json', 1), ('sat_witness_P6B7_d.json', 0), ('sat_witness_P7B6_d.json', 0)]


def unpack(z, P):
    s = z[:2]
    g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    vecs = {}
    for x in range(P):
        A = z[2 + 18 * x: 2 + 18 * (x + 1)]
        M = A[:9].reshape(3, 3) + 1j * A[9:].reshape(3, 3)
        Q, R = np.linalg.qr(M)
        d = np.diag(R)
        Q = Q * (d / np.where(abs(d) > 1e-300, abs(d), 1.0))
        for a in range(3):
            vecs[(x, a)] = np.sqrt(g) * Q[:, a]
    return g, vecs


def resid(z, P, edges):
    g, vecs = unpack(z, P)
    out = []
    for u, v in edges:
        a, b = vecs[u], vecs[v]
        c = (a.conj() @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
        out += [c.real, c.imag]
    return np.array(out)


def main():
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 20
    rng = np.random.default_rng(5)
    out = []
    for fn, idx in GRAPHS:
        d = json.load(open(os.path.join(TRACK, fn)))
        P = d['P']
        edges = [(tuple(u), tuple(v)) for u, v in d['witnesses'][idx]['cover_edges']]
        rec = {'file': fn, 'witness': idx, 'n_edges': len(edges)}
        for S in (2.0, 4.0, 7.0):
            best, bs, t0, starts = np.inf, None, time.time(), 0
            while time.time() - t0 < secs:
                z0 = np.concatenate([rng.uniform(-S, S, 2), rng.normal(size=18 * P)])
                lo = np.full(z0.size, -np.inf)
                hi = np.full(z0.size, np.inf)
                lo[:2], hi[:2] = -S, S
                r = least_squares(resid, z0, bounds=(lo, hi), args=(P, edges), method='trf', max_nfev=400,
                                  xtol=1e-15, ftol=1e-15, gtol=1e-15)
                starts += 1
                f = float(np.sum(r.fun ** 2))
                if f < best:
                    best, bs = f, r.x[:2].tolist()
            g = np.array([1.0, np.exp(bs[0]), np.exp(bs[1])])
            rec[f'S{S:g}'] = {'best_sq_residual': best, 'starts': starts, 's': bs,
                              'gmax_over_gmin': float(g.max() / g.min()), 's_at_bound': bool(max(abs(np.array(bs))) > S - 1e-3)}
        out.append(rec)
        print(json.dumps(rec), flush=True)
        json.dump(out, open(os.path.join(HERE, 'realize_probe.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
