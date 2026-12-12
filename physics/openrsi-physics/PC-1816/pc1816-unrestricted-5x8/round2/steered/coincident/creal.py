#!/usr/bin/env python3
"""Numerical realizability of a coincident-ray candidate (E, C) (track M2).  Numerical only.

Phi picture (as nonmax/real3.py): Alice's settings are unitary U_x (columns phi_{x,i}), G =
diag(1, e^{s1}, e^{s2}) with s = SMAX tanh(t) (WLOG diagonal: Schmidt basis).  Steered vector
s_{x,i} = Lambda conj(phi_{x,i}).  Conditions:
   edge (u,v)        phi_u^* G phi_v = 0
   coincidence (u,v) phi_u x phi_v = 0          (same ray, i.e. s_u ~ s_v)
   unitarity         U_x^* U_x = I
Least squares (scipy, trf) from random starts.  Returns best residual^2 and the point.
"""
import numpy as np
from scipy.optimize import least_squares

SMAX = 7.0


def unpack(z, P):
    n = 9 * P
    U = (z[:n] + 1j * z[n:2 * n]).reshape(P, 3, 3)
    t = z[2 * n:2 * n + 2]
    s = SMAX * np.tanh(t)
    g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    return U, g


def residual(z, P, E, C):
    U, g = unpack(z, P)
    r = []
    for x in range(P):
        M = U[x].conj().T @ U[x] - np.eye(3)
        r.append(M.real.ravel())
        r.append(M.imag.ravel())
    for (x, i), (y, j) in E:
        a = U[x][:, i]
        b = U[y][:, j]
        v = np.vdot(a, g * b) / np.sqrt(np.vdot(a, g * a).real * np.vdot(b, g * b).real)
        r.append([v.real, v.imag])
    for (x, i), (y, j) in C:
        a = U[x][:, i]
        b = U[y][:, j]
        cr = np.cross(a, b)
        r.append(cr.real)
        r.append(cr.imag)
    return np.concatenate([np.ravel(q) for q in r])


def start(P, rng):
    Us = []
    for x in range(P):
        Q, R = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
        Us.append(Q)
    Us = np.array(Us)
    t = rng.normal(size=2) * 0.5
    return np.concatenate([Us.real.ravel(), Us.imag.ravel(), t])


def test(P, E, C, starts=24, seed=0, max_nfev=3000):
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    for k in range(starts):
        z0 = start(P, rng)
        sol = least_squares(residual, z0, args=(P, E, C), method='trf', max_nfev=max_nfev, xtol=1e-15,
                            ftol=1e-15, gtol=1e-15)
        c = float(np.sum(sol.fun ** 2))
        if c < best[0]:
            best = (c, sol.x)
        if c < 1e-24:
            break
    return best


def min_ray_distance(z, P):
    U, g = unpack(z, P)
    d = np.inf
    for x in range(P):
        for y in range(x + 1, P):
            for i in range(3):
                for j in range(3):
                    a = U[x][:, i] / np.linalg.norm(U[x][:, i])
                    b = U[y][:, j] / np.linalg.norm(U[y][:, j])
                    d = min(d, 1 - abs(np.vdot(a, b)) ** 2)
    return d
