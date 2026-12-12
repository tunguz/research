#!/usr/bin/env python3
"""Own full-system solver for core 342 (independent of the track's region_real).

Unknowns: 15 complex Alice vectors (5 bases) and s3; the triangle slack delta = s2 + s3 - s1
is FIXED per run (s1 = 1, s2 = 1 - s3 + delta), s3 is a bounded free variable in
[1/26, (1 + delta)/2] (so s1 >= s2 >= s3 >= 1/26 for delta >= 0).  Different from the track:
state parametrized directly by (delta fixed, s3 free), solver = scipy 'trf' with bounds,
own analytic Jacobian, own seeds.  Residual = orthonormality + 14 G-adjacencies.
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares

from red342 import EDGES

NV = 15


def build_pairs(edges):
    pairs = []
    for x in range(5):
        for i in range(3):
            for j in range(i, 3):
                pairs.append((0, 3 * x + i, 3 * x + j, 1.0 if i == j else 0.0))
    for (x, i), (y, j) in edges:
        pairs.append((1, 3 * x + i, 3 * y + j, 0.0))
    return pairs


PAIRS = build_pairs(EDGES)


def gvec(s3, delta):
    s2 = 1.0 - s3 + delta
    return np.array([1.0, s2 * s2, s3 * s3]), np.array([0.0, -2 * s2, 2 * s3])  # g, dg/ds3


def resid_jac(z, delta, want_jac=True, fixed_s3=None):
    V = (z[:45] + 1j * z[45:90]).reshape(NV, 3)
    s3 = z[90] if fixed_s3 is None else fixed_s3
    g, dg = gvec(s3, delta)
    rows = []
    J = [] if want_jac else None
    for kind, a, b, off in PAIRS:
        w = np.ones(3) if kind == 0 else g
        val = np.vdot(V[a], w * V[b]) - off
        if a == b:
            comps = [('re', val.real)]
        else:
            comps = [('re', val.real), ('im', val.imag)]
        for part, rv in comps:
            rows.append(rv)
            if want_jac:
                jr = np.zeros(91 if fixed_s3 is None else 90)
                # d/d(Re va), d/d(Im va): val = sum conj(va) w vb
                # d val/d Re va_k = w_k vb_k ; d val / d Im va_k = -i w_k vb_k
                # d val/d Re vb_k = conj(va_k) w_k ; d val / d Im vb_k = i conj(va_k) w_k
                dRa = w * V[b]
                dIa = -1j * w * V[b]
                dRb = np.conj(V[a]) * w
                dIb = 1j * np.conj(V[a]) * w
                f = (lambda c: c.real) if part == 're' else (lambda c: c.imag)
                jr[3 * a:3 * a + 3] += f(dRa)
                jr[45 + 3 * a:45 + 3 * a + 3] += f(dIa)
                jr[3 * b:3 * b + 3] += f(dRb)
                jr[45 + 3 * b:45 + 3 * b + 3] += f(dIb)
                if fixed_s3 is None and kind == 1:
                    jr[90] = f(np.vdot(V[a], dg * V[b]))
                J.append(jr)
    r = np.array(rows)
    if want_jac:
        return r, np.array(J)
    return r


def random_start(rng, delta, s3=None):
    V = []
    for _ in range(5):
        Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
        V.extend(Q.T)
    V = np.array(V)
    lo, hi = 1.0 / 26, (1.0 + delta) / 2
    if s3 is None:
        s3 = rng.uniform(lo, hi)
    return np.concatenate([V.real.ravel(), V.imag.ravel(), [s3]])


def solve(delta, seed, nfev=3000, z0=None, fixed_s3=None):
    rng = np.random.default_rng(seed)
    if z0 is None:
        z0 = random_start(rng, delta, fixed_s3)
    lo, hi = 1.0 / 26, (1.0 + delta) / 2
    if fixed_s3 is None:
        z0[90] = np.clip(z0[90], lo, hi)
        lb = np.full(91, -np.inf)
        ub = np.full(91, np.inf)
        lb[90], ub[90] = lo, hi
        fun = lambda z: resid_jac(z, delta, False)
        jac = lambda z: resid_jac(z, delta, True)[1]
        sol = least_squares(fun, z0, jac=jac, bounds=(lb, ub), method='trf', xtol=1e-15, ftol=1e-15,
                            gtol=1e-15, max_nfev=nfev)
    else:
        fun = lambda z: resid_jac(np.concatenate([z, [fixed_s3]]), delta, False, fixed_s3)
        jac = lambda z: resid_jac(np.concatenate([z, [fixed_s3]]), delta, True, fixed_s3)[1]
        sol = least_squares(fun, z0[:90], jac=jac, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                            max_nfev=nfev)
    x = sol.x if fixed_s3 is None else np.concatenate([sol.x, [fixed_s3]])
    r = resid_jac(x, delta, False, fixed_s3)
    return float(np.sum(r ** 2)), x
