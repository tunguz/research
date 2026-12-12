#!/usr/bin/env python3
"""K5 audit: independent implementation of the per-input bad-set problem for the pdF rule.

Rule pdF: theta(n) = 1 - (S + Delta n_z)/(2T), uniform measure on the whole sphere.
A frame is a finite list of rows (p_i, h_i, t_i): p_i > 0, |h_i| = 1, t_i = q_i/p_i >= 0 with
   sum p_i = S, sum p_i h_i = Delta z, sum p_i t_i = s3      (doubling trick makes any such data a frame)
Row i is bad at n iff (1 + n.h_i)/(2(1+t_i)) <= theta(n)  <=>  n.K_i <= C_i with
   K_i = T h_i + (1+t_i) Delta z,   C_i = (1+t_i)(S + 2 s3) - T.
Written from scratch (no import of the track's core.py).  Exact area: integration over LATITUDE circles
(dA = dz dphi), the admissible azimuth set at height z is an intersection of arcs computed in closed form;
composite Gauss-Legendre in z between the tangency breakpoints.  (The track integrates along meridians.)
"""
import numpy as np


def spec(s):
    s1, s2, s3 = map(float, s)
    return s1, s2, s3, s1 + s2, s1 - s2, s1 + s2 + s3


# ---------------------------------------------------------------- frames from the isometry parametrisation
def frame_from_x(x, K, s):
    """x = (Re Z, Im Z, tau) with Z in C^{K x 2}; Q = polar/QR isometry; w_i = conj(Q_i) * sqrt(s1,s2);
    q = s3 * softmax(tau).  Returns arrays p (K,), h (K,3), t (K,)."""
    s1, s2, s3, S, Dl, T = spec(s)
    Z = (np.asarray(x[:2 * K]) + 1j * np.asarray(x[2 * K:4 * K])).reshape(K, 2)
    # polar decomposition (different from the track's QR): Q = Z (Z^dag Z)^{-1/2}
    M = Z.conj().T @ Z
    ev, U = np.linalg.eigh(M)
    ev = np.clip(ev, 1e-300, None)
    Q = Z @ (U @ np.diag(ev ** -0.5) @ U.conj().T)
    W = Q.conj() * np.sqrt(np.array([s1, s2]))[None, :]
    p = np.sum(np.abs(W) ** 2, axis=1)
    hx = 2 * np.real(W[:, 0] * np.conj(W[:, 1]))
    hy = 2 * np.imag(np.conj(W[:, 0]) * W[:, 1])
    hz = np.abs(W[:, 0]) ** 2 - np.abs(W[:, 1]) ** 2
    pp = np.where(p > 1e-300, p, 1.0)
    h = np.stack([hx, hy, hz], axis=1) / pp[:, None]
    tau = np.asarray(x[4 * K:5 * K], dtype=float)
    e = np.exp(tau - tau.max())
    q = s3 * e / e.sum()
    t = q / pp
    keep = p > 1e-14 * S
    return p[keep], h[keep], t[keep], q[keep]


def check_frame(p, h, t, s, tol=1e-9):
    s1, s2, s3, S, Dl, T = spec(s)
    ok = abs(p.sum() - S) < tol and np.allclose((p[:, None] * h).sum(0), [0, 0, Dl], atol=tol) \
        and abs((p * t).sum() - s3) < tol * 10 and np.allclose(np.linalg.norm(h, axis=1), 1, atol=1e-8)
    return bool(ok)


def planes(h, t, s):
    s1, s2, s3, S, Dl, T = spec(s)
    Kv = T * h + ((1 + t) * Dl)[:, None] * np.array([0, 0, 1.0])[None, :]
    Cv = (1 + t) * (S + 2 * s3) - T
    return Kv, Cv


# ---------------------------------------------------------------- grid evaluation (for optimisation)
def fib_grid(N, rot=0.0):
    k = np.arange(N)
    z = -1 + (2 * k + 1) / N
    ph = rot + k * np.pi * (3 - np.sqrt(5))
    r = np.sqrt(1 - z * z)
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)


def bad_fraction_grid(h, t, s, G):
    Kv, Cv = planes(h, t, s)
    return float(np.mean(np.all(G @ Kv.T <= Cv[None, :], axis=1)))


def soft_bad(h, t, s, G, tau):
    """soft-AND of the rows: prod_i sigmoid((C_i - n.K_i)/(T tau)) averaged (different surrogate from the track)."""
    s1, s2, s3, S, Dl, T = spec(s)
    Kv, Cv = planes(h, t, s)
    m = (Cv[None, :] - G @ Kv.T) / (T * tau)
    ls = -np.logaddexp(0, -m)          # log sigmoid
    return float(np.mean(np.exp(ls.sum(axis=1))))


# ---------------------------------------------------------------- exact area by latitude integration
def _arc_intersection_measure(lo, hi):
    """lo, hi: arrays (K,) of arcs [lo_i, hi_i] (hi - lo in [0, 2pi]); returns measure of the intersection on S^1."""
    segs = [(0.0, 2 * np.pi)]
    for a, b in zip(lo, hi):
        L = b - a
        if L >= 2 * np.pi - 1e-15:
            continue
        if L <= 0:
            return 0.0
        a = a % (2 * np.pi)
        b = a + L
        arc = [(a, min(b, 2 * np.pi))]
        if b > 2 * np.pi:
            arc.append((0.0, b - 2 * np.pi))
        new = []
        for (u, v) in segs:
            for (c, d) in arc:
                x, y = max(u, c), min(v, d)
                if y > x:
                    new.append((x, y))
        segs = new
        if not segs:
            return 0.0
    return sum(v - u for u, v in segs)


def L_of_z(z, Kv, Cv):
    rho = np.sqrt(max(0.0, 1 - z * z))
    R = np.hypot(Kv[:, 0], Kv[:, 1])
    b = Cv - Kv[:, 2] * z
    lo, hi = [], []
    for i in range(len(Cv)):
        A = rho * R[i]
        if A <= b[i]:
            continue                      # whole circle allowed
        if -A > b[i]:
            return 0.0                    # nothing allowed
        d = np.arccos(np.clip(b[i] / A, -1, 1))
        ph = np.arctan2(Kv[i, 1], Kv[i, 0])
        lo.append(ph + d)
        hi.append(ph + 2 * np.pi - d)
    if not lo:
        return 2 * np.pi
    return _arc_intersection_measure(np.array(lo), np.array(hi))


def exact_area_fraction(h, t, s, panels=400, order=12):
    """Normalised measure of the bad set (whole sphere)."""
    Kv, Cv = planes(h, t, s)
    # breakpoints: tangencies (1-z^2) R^2 = (C - Kz z)^2 and z = +-1
    bps = [-1.0, 1.0]
    R2 = Kv[:, 0] ** 2 + Kv[:, 1] ** 2
    for i in range(len(Cv)):
        a = R2[i] + Kv[i, 2] ** 2
        bq = -2 * Cv[i] * Kv[i, 2]
        c = Cv[i] ** 2 - R2[i]
        disc = bq * bq - 4 * a * c
        if disc < 0 and disc > -1e-9 * (bq * bq + abs(4 * a * c) + 1e-300):
            disc = 0.0                    # double root (vertical K_i): keep the step location as a breakpoint
        if disc >= 0 and a > 0:
            for r in ((-bq + np.sqrt(disc)) / (2 * a), (-bq - np.sqrt(disc)) / (2 * a)):
                if -1 < r < 1:
                    bps.append(float(r))
    bps = np.unique(np.array(bps))
    xg, wg = np.polynomial.legendre.leggauss(order)
    total = 0.0
    for a, b in zip(bps[:-1], bps[1:]):
        # graded panels towards both ends of each sub-interval (sqrt singularities at tangencies)
        u = np.linspace(0, 1, panels + 1)
        u = 0.5 - 0.5 * np.cos(np.pi * u)
        edges = a + (b - a) * u
        for e0, e1 in zip(edges[:-1], edges[1:]):
            zm, zr = (e0 + e1) / 2, (e1 - e0) / 2
            for xx, ww in zip(xg, wg):
                total += ww * zr * L_of_z(zm + zr * xx, Kv, Cv)
    return total / (4 * np.pi)


# ---------------------------------------------------------------- closed forms
def band_zone(s, lam):
    """two rows h = +z (p=s1, t1 = lam s3/s1), h = -z (p=s2, t2 = (1-lam) s3/s2); bad zone zlo <= n_z <= zhi."""
    s1, s2, s3, S, Dl, T = spec(s)
    t1, t2 = lam * s3 / s1, (1 - lam) * s3 / s2
    # +z row bad iff n_z (T + (1+t1) Dl) <= C1 ; -z row bad iff n_z ((1+t2) Dl - T) <= C2
    C1 = (1 + t1) * (S + 2 * s3) - T
    C2 = (1 + t2) * (S + 2 * s3) - T
    zhi = min(1.0, C1 / (T + (1 + t1) * Dl))
    zlo = max(-1.0, -C2 / (T - (1 + t2) * Dl))
    return max(0.0, (zhi - zlo) / 2)


def band_frame(s, lam):
    s1, s2, s3, S, Dl, T = spec(s)
    p = np.array([s1, s2])
    h = np.array([[0, 0, 1.0], [0, 0, -1.0]])
    t = np.array([lam * s3 / s1, (1 - lam) * s3 / s2])
    return p, h, t


def pdF_bound(s):
    s1, s2, s3, S, Dl, T = spec(s)
    return (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3))
