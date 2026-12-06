#!/usr/bin/env python3
"""Fast realizability test for G-adjacency graphs (parallel random starts).

Alice's bases U_x = exp(i H_x) (9 real parameters each); G = diag(1, e^{s1}, e^{s2})
with s = SMAX * tanh(t), so the state keeps Schmidt rank 3 with eigenvalue
ratios of G at most e^{2 SMAX}.  Residuals: Re/Im of phi_u^* G phi_v on edges.
A graph counts as realizable when some start drives the squared residual
below TOL; solutions that exist only as G degenerates never reach it.
"""
import numpy as np
from scipy.optimize import least_squares

SMAX = 5.0
TOL = 1e-20


def herm(p):
    H = np.zeros((3, 3), complex)
    H[0, 0], H[1, 1], H[2, 2] = p[0], p[1], p[2]
    H[0, 1] = p[3] + 1j * p[4]
    H[0, 2] = p[5] + 1j * p[6]
    H[1, 2] = p[7] + 1j * p[8]
    H[1, 0], H[2, 0], H[2, 1] = np.conj(H[0, 1]), np.conj(H[0, 2]), np.conj(H[1, 2])
    return H


def unitary(p):
    w, V = np.linalg.eigh(herm(p))
    return (V * np.exp(1j * w)) @ V.conj().T


def unpack(z, P):
    U = np.array([unitary(z[9 * x:9 * x + 9]) for x in range(P)])
    s = SMAX * np.tanh(z[9 * P:9 * P + 2])
    g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    return U, g


def residuals(z, P, edges, extra=None):
    U, g = unpack(z, P)
    r = []
    for (x, i), (y, j) in edges:
        v = np.vdot(U[x][:, i], g * U[y][:, j])
        r.append(v.real)
        r.append(v.imag)
    if extra is not None:
        r.extend(extra(U, g))
    n = 9 * P + 2
    if len(r) < n:
        r.extend([0.0] * (n - len(r)))
    return np.array(r)


def one_start(args):
    edges, P, seed = args
    rng = np.random.default_rng(seed)
    z0 = np.concatenate([rng.normal(scale=2.0, size=9 * P), rng.normal(scale=0.7, size=2)])
    try:
        res = least_squares(residuals, z0, args=(P, edges), method='lm',
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=200 * (9 * P + 3))
    except Exception:
        return np.inf, None
    return 2 * res.cost, res.x


def test(edges, P, pool, starts=32, seed0=0):
    edges = [tuple(map(tuple, e)) for e in edges]
    jobs = [(edges, P, seed0 + k) for k in range(starts)]
    best = (np.inf, None)
    for c, z in pool.imap_unordered(one_start, jobs):
        if c < best[0]:
            best = (c, z)
    return best[0] < TOL, best[0], best[1]
