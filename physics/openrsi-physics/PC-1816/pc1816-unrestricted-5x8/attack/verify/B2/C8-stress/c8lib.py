#!/usr/bin/env python3
"""Helpers for the C8 stress test (track B2 numerical controls).  Imports the archived tools read-only.

Run every script here with PYTHONDONTWRITEBYTECODE=1 so that no __pycache__ is written next to the
archived modules.
"""
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
B2 = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11')
NONMAX = os.path.join(ROOT, 'nonmax')
for p in (NONMAX, B2):
    if p not in sys.path:
        sys.path.insert(0, p)


def init_worker(smax):
    for p in (NONMAX, B2):
        if p not in sys.path:
            sys.path.insert(0, p)
    import real3
    real3.SMAX = float(smax)


def edges_from_json(lst):
    out = []
    for u, v in lst:
        u, v = tuple(u), tuple(v)
        out.append((u, v) if u < v else (v, u))
    return sorted(set(out))


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], max(len(parts), 1), parts


def one_seed(args):
    """Same as real3.one_start, but also returns the seed and the G parameters of the end point."""
    import real3 as R3
    P, edges, seed, smax, nfev = args
    R3.SMAX = float(smax)
    pb = R3.Problem(P, edges)
    try:
        rng = np.random.default_rng(seed)
        z0 = pb.start(rng)
        from scipy.optimize import least_squares
        res = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                            max_nfev=nfev)
        c = 2 * res.cost
        z = res.x
    except Exception:
        return seed, float('inf'), None
    return seed, float(c), z


def continue_from(args):
    """LM continuation from z (given for bound smax0) at bound smax1 with max_nfev = nfev.
    The Schmidt parameters s = SMAX tanh(t) are kept fixed when the bound changes."""
    import real3 as R3
    from scipy.optimize import least_squares
    P, edges, z, smax0, smax1, nfev = args
    z = np.array(z, dtype=float).copy()
    t = z[-2:]
    s = smax0 * np.tanh(t)
    s = np.clip(s, -smax1 * (1 - 1e-12), smax1 * (1 - 1e-12))
    z[-2:] = np.arctanh(s / smax1)
    R3.SMAX = float(smax1)
    pb = R3.Problem(P, edges)
    res = least_squares(pb.fun, z, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return float(2 * res.cost), res.x


def gparams(z, smax):
    t = np.array(z[-2:], dtype=float)
    s = smax * np.tanh(t)
    g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    return {'s': [float(s[0]), float(s[1])], 'abs_s_over_smax': [float(abs(s[0]) / smax), float(abs(s[1]) / smax)],
            'g_normalized': [float(x) for x in g / g.sum()],
            'log_eig_ratio': float(np.log(g.max() / g.min()))}


def alice_unitary_defect(z, P):
    """max |M_x^* M_x - I| and max |phi_u^* G phi_v| are what real3 minimizes; recompute independently."""
    nvec = 3 * P
    V = (z[:3 * nvec] + 1j * z[3 * nvec:6 * nvec]).reshape(nvec, 3)
    return V
