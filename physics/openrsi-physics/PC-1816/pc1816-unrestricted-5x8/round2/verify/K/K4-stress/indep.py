#!/usr/bin/env python3
"""K4-stress: independent bad-set measure evaluator (written from the proof text, not from core.py).

Frame: rows v_i in C^3 with sum_i v_i v_i^dag = D = diag(s1,s2,s3).  v_i = (w_i, gamma_i),
p_i = |w_i|^2, y_i = p_i h_i = Bloch vector of w_i w_i^dag (unnormalised), q_i = |gamma_i|^2.
Common ray e(n) = (c(n), 0):  |e^dag v_i|^2 = (p_i + n.y_i)/2, r_i = |e^dag v_i|^2/(p_i+q_i).
Bad set: {n : r_i(n) <= theta(n) for all i}, theta(n) = th0 - th1 n_z.

Method: slice the sphere at height z (Archimedes: dA = dz dphi).  At height z every condition is
   rho (y_ix cos phi + y_iy sin phi) <= c_i(z) := 2 theta(z)(p_i+q_i) - p_i - y_iz z,  rho = sqrt(1-z^2),
an arc of the circle, computed in closed form.  The bad azimuth length L(z) is the exact length of
the intersection of the arcs; the z-integral is done (a) by a vectorised midpoint rule (fast) or
(b) by scipy.integrate.quad with breakpoints at every tangency height (accurate).
This is a different discretisation from core.exact_measure (which integrates in psi along meridians
and uses a midpoint rule in phi), so agreement is a genuine cross-check.
"""
import numpy as np
from scipy.integrate import quad

TWO_PI = 2 * np.pi
RULES = ('symH', 'symF', 'asymH', 'asymF', 'pdF', 'pdH')


def sp(s):
    s1, s2, s3 = [float(x) for x in s]
    return s1, s2, s3, s1 + s2, s1 - s2, s1 + s2 + s3


def theta_coef(rule, s):
    """theta(n) = th0 - th1 n_z, from the proof text (results.json 'proof')."""
    s1, s2, s3, S, Dl, T = sp(s)
    if rule in ('symH', 'symF'):
        return 0.5, 0.0
    if rule == 'asymH':
        return 1 - S / (2 * T), 0.0
    if rule == 'asymF':
        return 1 - s2 / T, 0.0
    if rule in ('pdF', 'pdH'):
        return 1 - S / (2 * T), Dl / (2 * T)
    raise ValueError(rule)


def bound(rule, s):
    """the six proven one-input bounds (Steps 4a-4d of the proof)."""
    s1, s2, s3, S, Dl, T = sp(s)
    Q = 2 * s1 * (2 * s1 + s3) / T
    return {'symH': s3 / s1, 'symF': (s3 + Dl) / (2 * s1), 'asymH': 2 * s3 / s1,
            'asymF': (s3 + Dl) / s1, 'pdF': 2 * (s3 + Dl) / Q, 'pdH': 4 * s3 / Q}[rule]


def hemi(rule):
    return rule.endswith('H')


def data(V):
    V = np.asarray(V, dtype=complex)
    w1, w2, g = V[:, 0], V[:, 1], V[:, 2]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    # Bloch vector of w w^dag (unnormalised): (2 Re(w1 conj w2), 2 Im(conj(w1) w2)... ) sign of y irrelevant
    # for measures only up to reflection; use the standard one: <sigma_x> = 2Re(conj(w1) w2),
    # <sigma_y> = 2 Im(conj(w1) w2), <sigma_z> = |w1|^2 - |w2|^2 for the qubit vector (w1, w2)^*?  We need
    # |c^dag w|^2 = (p + n.y)/2 with c the ray of Bloch vector n: c = (cos t/2, e^{i f} sin t/2).
    # |c^dag w|^2 = |cos(t/2) w1 + e^{-i f} sin(t/2) w2|^2 = (p + cos t (|w1|^2-|w2|^2)
    #               + sin t * 2 Re(e^{-i f} conj(w1) w2))/2  -> y = (2Re(conj(w1) w2), 2Im(conj(w1) w2), |w1|^2-|w2|^2)
    y = np.stack([2 * np.real(np.conj(w1) * w2), 2 * np.imag(np.conj(w1) * w2),
                  np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    q = np.abs(g) ** 2
    keep = p > 1e-300
    return p[keep], y[keep], q[keep]


def ray(n):
    t = np.arccos(np.clip(n[2], -1, 1))
    f = np.arctan2(n[1], n[0])
    return np.array([np.cos(t / 2), np.exp(1j * f) * np.sin(t / 2), 0.0])


def bad_length(z, p, y, q, th0, th1):
    """exact azimuthal length of the bad set at heights z (array)."""
    z = np.atleast_1d(np.asarray(z, dtype=float))
    rho = np.sqrt(np.clip(1 - z * z, 0, None))
    th = th0 - th1 * z                                         # (N,)
    c = 2 * th[:, None] * (p + q)[None, :] - p[None, :] - y[None, :, 2] * z[:, None]   # (N,K)
    M = np.hypot(y[:, 0], y[:, 1])                              # (K,)
    R = rho[:, None] * M[None, :]
    ph0 = np.arctan2(y[:, 1], y[:, 0])
    with np.errstate(divide='ignore', invalid='ignore'):
        u = np.where(R > 1e-14, c / np.where(R > 1e-14, R, 1.0), np.where(c >= 0, 2.0, -2.0))
    full = u >= 1
    empty = u <= -1
    half = np.pi - np.arccos(np.clip(u, -1, 1))                # half width of the bad arc
    centre = np.broadcast_to(ph0[None, :] + np.pi, u.shape)
    N, K = u.shape
    # endpoints (full arcs get dummy endpoints that never matter)
    a = np.where(full, 0.0, centre - half) % TWO_PI
    b = np.where(full, np.pi, centre + half) % TWO_PI
    E = np.sort(np.concatenate([a, b], axis=1), axis=1)        # (N,2K)
    E2 = np.concatenate([E, E[:, :1] + TWO_PI], axis=1)
    lens = np.diff(E2, axis=1)                                 # (N,2K)
    mids = (E2[:, :-1] + E2[:, 1:]) / 2
    d = (mids[:, :, None] - centre[:, None, :] + np.pi) % TWO_PI - np.pi   # (N,2K,K)
    inside = (np.abs(d) <= half[:, None, :]) | full[:, None, :]
    ok = np.all(inside, axis=2)
    L = np.sum(lens * ok, axis=1)
    L = np.where(np.any(empty, axis=1), 0.0, L)
    allfull = np.all(full, axis=1)
    L = np.where(allfull, TWO_PI, L)
    return L


def measure_mid(V, rule, s, N=20000):
    p, y, q = data(V)
    th0, th1 = theta_coef(rule, s)
    if hemi(rule):
        z = (np.arange(N) + 0.5) / N
        return float(np.mean(bad_length(z, p, y, q, th0, th1)) / TWO_PI)
    z = -1 + (2 * np.arange(N) + 1) / N
    return float(np.mean(bad_length(z, p, y, q, th0, th1)) / TWO_PI)


def breakpoints(p, y, q, th0, th1, lo, hi):
    A = 2 * th0 * (p + q) - p
    B = -2 * th1 * (p + q) - y[:, 2]
    M2 = y[:, 0] ** 2 + y[:, 1] ** 2
    pts = [lo, hi]
    for Ai, Bi, Mi in zip(A, B, M2):
        a2, a1, a0 = Bi * Bi + Mi, 2 * Ai * Bi, Ai * Ai - Mi
        if Mi < 1e-28:
            if abs(Bi) > 1e-300:
                pts.append(-Ai / Bi)
            continue
        disc = a1 * a1 - 4 * a2 * a0
        if disc >= 0 and a2 > 0:
            r = np.sqrt(disc)
            pts += [(-a1 - r) / (2 * a2), (-a1 + r) / (2 * a2)]
    pts = np.unique(np.clip(np.array(pts), lo, hi))
    return pts


def measure_quad(V, rule, s, epsabs=1e-13, epsrel=1e-12):
    p, y, q = data(V)
    th0, th1 = theta_coef(rule, s)
    lo, hi = (0.0, 1.0) if hemi(rule) else (-1.0, 1.0)
    pts = breakpoints(p, y, q, th0, th1, lo, hi)
    f = lambda z: float(bad_length(np.array([z]), p, y, q, th0, th1)[0])
    tot, err = 0.0, 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        if b - a < 1e-15:
            continue
        v, e = quad(f, a, b, epsabs=epsabs, epsrel=epsrel, limit=400)
        tot += v
        err += e
    norm = TWO_PI if hemi(rule) else 2 * TWO_PI
    return tot / norm, err / norm


def measure_mc(V, rule, s, N, rng):
    """plain Monte Carlo with uniform points (independent sanity check)."""
    p, y, q = data(V)
    th0, th1 = theta_coef(rule, s)
    g = rng.normal(size=(N, 3))
    g /= np.linalg.norm(g, axis=1)[:, None]
    if hemi(rule):
        g[:, 2] = np.abs(g[:, 2])
    r = (p[None, :] + g @ y.T) / (2 * (p + q)[None, :])
    th = th0 - th1 * g[:, 2]
    bad = np.all(r <= th[:, None], axis=1)
    return float(np.mean(bad))


# ------------------------------------------------------------- frame parametrisations (complete)
def frame_from_params(x, K, s):
    """x -> frame with K top-block outcomes (each doubled with +-gamma so the cross block vanishes).
    Z (K x 2 complex) -> thin QR -> isometry Qm;  w_i = (sqrt s1 conj Qm_i1, sqrt s2 conj Qm_i2);
    q_i = s3 x_i^2 / sum x^2 (exact zeros allowed).  Complete for the bad-set problem with K outcomes."""
    s1, s2, s3 = [float(t) for t in s]
    Z = (x[:2 * K] + 1j * x[2 * K:4 * K]).reshape(K, 2)
    Qm, _ = np.linalg.qr(Z)
    W = np.array([np.sqrt(s1), np.sqrt(s2)])[None, :] * Qm.conj()
    t = x[4 * K:5 * K] ** 2
    qv = s3 * t / t.sum() if t.sum() > 0 else np.full(K, s3 / K)
    rows = []
    for w, qi in zip(W, qv):
        rows.append(np.concatenate([w, [np.sqrt(qi)]]) / np.sqrt(2))
        rows.append(np.concatenate([w, [-np.sqrt(qi)]]) / np.sqrt(2))
    return np.array(rows)


def resolves(V, s, tol=1e-9):
    V = np.asarray(V)
    return np.allclose(V.T @ V.conj(), np.diag(np.asarray(s, dtype=float)), atol=tol)


def frame_E(s):
    s1, s2, s3 = s
    return np.array([[np.sqrt(s1 / 2), 0, np.sqrt(s3 / 2)], [np.sqrt(s1 / 2), 0, -np.sqrt(s3 / 2)],
                     [0, np.sqrt(s2), 0]], dtype=complex)


def frame_Ep(s):
    s1, s2, s3 = s
    return np.array([[np.sqrt(s1), 0, 0], [0, np.sqrt(s2 / 2), np.sqrt(s3 / 2)],
                     [0, np.sqrt(s2 / 2), -np.sqrt(s3 / 2)]], dtype=complex)
