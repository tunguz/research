#!/usr/bin/env python3
"""Spot-check: an orthonormal basis (e0,e1,e2) of C^3 with e0 _|_ p, e1 _|_ q, e2 _|_ r exists iff
a^2+b^2+c^2+2abc <= 1 (a,b,c = |<p,q>|,|<q,r>|,|<p,r>| for unit p,q,r).  Numerical, random triples."""
import numpy as np
from scipy.optimize import least_squares

rng = np.random.default_rng(3)


def U(z):
    Q, R = np.linalg.qr(z[:9].reshape(3, 3) + 1j * z[9:].reshape(3, 3))
    return Q


def best(p, q, r):
    f = lambda z: np.concatenate([[np.vdot(U(z)[:, 0], p).real, np.vdot(U(z)[:, 0], p).imag,
                                   np.vdot(U(z)[:, 1], q).real, np.vdot(U(z)[:, 1], q).imag,
                                   np.vdot(U(z)[:, 2], r).real, np.vdot(U(z)[:, 2], r).imag]])
    return min(np.linalg.norm(least_squares(f, rng.normal(size=18), xtol=1e-14, ftol=1e-14, gtol=1e-14).fun)
               for _ in range(12))


agree = 0; n = 0; rows = []
for t in range(40):
    base = rng.normal(size=3) + 1j * rng.normal(size=3)
    s = rng.uniform(0.0, 2.0)
    vs = [base + s * (rng.normal(size=3) + 1j * rng.normal(size=3)) for _ in range(3)]
    p, q, r = [v / np.linalg.norm(v) for v in vs]
    a, b, c = abs(np.vdot(p, q)), abs(np.vdot(q, r)), abs(np.vdot(p, r))
    lhs = a * a + b * b + c * c + 2 * a * b * c
    m = best(p, q, r)
    feas = m < 1e-7
    pred = lhs <= 1
    if abs(lhs - 1) > 1e-3:
        n += 1; agree += (feas == pred)
    rows.append((round(lhs, 4), feas, float(m)))
print('decisive cases', n, 'agree', agree)
print(sorted(rows)[:6], sorted(rows)[-6:])
