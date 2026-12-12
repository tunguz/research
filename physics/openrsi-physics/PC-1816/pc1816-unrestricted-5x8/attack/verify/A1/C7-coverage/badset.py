#!/usr/bin/env python3
"""Independent single-input bad-set evaluator for claim C7 (audit of test_hemisphere.py part C).

Model (re-derived independently): one input's filtered frame reduces, for the bad-set question,
to base data (a_k, q_k), k=1..K, with a_k in R^3 (a_k = p_k h_k), q_k >= 0 and
    sum_k |a_k| = S = s1+s2,   sum_k a_k = (s1-s2) e_z,   sum_k q_k = r = s3.
Bad set on the northern hemisphere H:  B = {n in H : n.a_k <= q_k for all k}.
Every such data set is realised by an actual frame (double each outcome with third coordinate
+-sqrt(q_k/2)), and every frame gives such data, so this is the complete family.

Exact-in-z evaluation: by Archimedes (z, psi) ~ U[0,1] x U[0,2pi) on H.  At azimuth psi,
n.a_k = R cos(phi - phi0) with phi the polar angle, so constraint k removes the open phi-interval
(phi0-alpha, phi0+alpha), alpha = arccos(q_k/R) (if q_k < R).  The removed z-length per psi is
computed exactly (interval union), then averaged over Npsi midpoint azimuths.

Parametrisation (complete): Z in C^{K x 2} -> isometry Q (QR), w_k = (sqrt s1 conj Q_k1, sqrt s2 conj Q_k2),
a_k = Bloch(w_k) * |w_k|^2;  q = r * softmax(t).
"""
import numpy as np


def config_from_x(x, K, s):
    Z = (x[:2 * K] + 1j * x[2 * K:4 * K]).reshape(K, 2)
    Q, _ = np.linalg.qr(Z)
    w1 = np.sqrt(s[0]) * np.conj(Q[:, 0])
    w2 = np.sqrt(s[1]) * np.conj(Q[:, 1])
    a = np.stack([2 * np.real(np.conj(w1) * w2), 2 * np.imag(np.conj(w1) * w2),
                  np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    t = x[4 * K:5 * K]
    e = np.exp(t - t.max())
    q = s[2] * e / e.sum()
    return a, q


def check_config(a, q, s, tol=1e-9):
    S, D = s[0] + s[1], s[0] - s[1]
    ok = abs(np.linalg.norm(a, axis=1).sum() - S) < tol
    ok &= np.allclose(a.sum(axis=0), [0, 0, D], atol=tol)
    ok &= abs(q.sum() - s[2]) < tol and (q >= -tol).all()
    return bool(ok)


def bad_measure_exact(a, q, npsi=4096):
    """Hemisphere probability of B, exact in z, midpoint rule in psi."""
    psi = (np.arange(npsi) + 0.5) * (2 * np.pi / npsi)
    c = np.cos(psi)[:, None] * a[None, :, 0] + np.sin(psi)[:, None] * a[None, :, 1]   # npsi x K
    A = np.broadcast_to(a[None, :, 2], c.shape)
    R = np.sqrt(c ** 2 + A ** 2)
    phi0 = np.arctan2(c, A)
    with np.errstate(invalid='ignore', divide='ignore'):
        ratio = np.where(R > 0, q[None, :] / np.where(R > 0, R, 1.0), 2.0)
    active = ratio < 1.0
    alpha = np.arccos(np.clip(ratio, -1, 1))
    lo = np.clip(phi0 - alpha, 0.0, np.pi / 2)
    hi = np.clip(phi0 + alpha, 0.0, np.pi / 2)
    nonempty = active & (hi > lo)
    # removed z-interval: (cos hi, cos lo)
    zs = np.where(nonempty, np.cos(hi), 2.0)
    ze = np.where(nonempty, np.cos(lo), 2.0)
    order = np.argsort(zs, axis=1)
    zs = np.take_along_axis(zs, order, axis=1)
    ze = np.take_along_axis(ze, order, axis=1)
    prev = np.maximum.accumulate(np.concatenate([np.full((npsi, 1), -1.0), ze[:, :-1]], axis=1), axis=1)
    covered = np.clip(ze - np.maximum(zs, prev), 0.0, None)
    covered = np.where(zs < 1.5, covered, 0.0)
    removed = covered.sum(axis=1)
    return float(1.0 - removed.mean())


def bad_measure_grid(a, q, grid):
    """Grid version (as in test_hemisphere): fraction of grid points with n.a_k <= q_k for all k."""
    return float(np.mean(((grid @ a.T) - q[None, :]).max(axis=1) <= 0))


def relaxed_measure_grid(a, q, grid, r):
    """Positive-control objective: {n in H: sum_k (n.a_k)^+ <= r} (a relaxation of B)."""
    return float(np.mean(np.clip(grid @ a.T, 0, None).sum(axis=1) <= r))


def hemisphere_grid(N, rotate=0.0):
    k = np.arange(N)
    z = (k + 0.5) / N
    ga = np.pi * (3 - np.sqrt(5))
    ph = rotate + ga * k
    rr = np.sqrt(1 - z ** 2)
    return np.stack([rr * np.cos(ph), rr * np.sin(ph), z], axis=1)


def extremal(s):
    a = np.array([[0, 0, s[0]], [0, 0, -s[1]]], dtype=float)
    q = np.array([s[2], 0.0])
    return a, q
