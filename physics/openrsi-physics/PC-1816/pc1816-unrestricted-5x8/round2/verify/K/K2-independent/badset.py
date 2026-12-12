"""Independent evaluator of the threshold-1/2 bad set of one input (claim K2).

Frame: v_i = D^{1/2} gamma_i with sum gamma_i gamma_i^dag = I (rank-one POVM), D = diag(s).
Write v_i = (w_i, g_i), p_i = |w_i|^2, q_i = |g_i|^2, P_i = p_i h_i (Bloch vector of w_i).
With e(n) = (c(n), 0): |e^dag v_i|^2 = (p_i + n.P_i)/2, and r_i <= 1/2 <=> q_i - n.P_i >= 0.
Bad set B = {n in H : q_i - n.P_i >= 0 for all i}, H = {n_z >= 0}.

Method (different from the track's meridian integration): integrate along LATITUDE
circles n_z = z.  On each circle every constraint is an arc in the azimuth phi whose
endpoints are found in closed form; the length L(z) of the intersection is exact
(segment decomposition by sorted endpoints + midpoint test).  mu_H(B) = (1/2pi) int_0^1 L(z) dz
(Archimedes: dA = dz dphi).  The z-axis is split at all exact breakpoints (tangencies of a
latitude circle with a constraint circle, and z-coordinates of pairwise intersections of
constraint circles), so L is smooth inside each piece; pieces are integrated either by
Gauss-Legendre after the substitution z = a + (b-a)(1-cos(pi t))/2 (removes sqrt endpoint
singularities) or by adaptive scipy quad.
"""
import numpy as np
from scipy import integrate

TWO_PI = 2.0 * np.pi


def frame_from_x(x, K, s):
    """real vector (6K) -> K x 3 frame resolving diag(s) (via QR isometry)."""
    M = (x[:3 * K] + 1j * x[3 * K:]).reshape(K, 3)
    Q, _ = np.linalg.qr(M)
    return np.conj(Q) * np.sqrt(np.asarray(s, float))[None, :]


def frame_stats(v):
    w = v[:, :2]
    g = v[:, 2]
    p = (np.abs(w) ** 2).sum(1)
    q = np.abs(g) ** 2
    P = np.stack([2 * np.real(w[:, 0] * np.conj(w[:, 1])),
                  2 * np.imag(np.conj(w[:, 0]) * w[:, 1]),
                  np.abs(w[:, 0]) ** 2 - np.abs(w[:, 1]) ** 2], 1)
    return p, q, P


def ray(nvec):
    """qubit ray with Bloch vector n (for direct checks)."""
    x, y, z = nvec
    th = np.arccos(np.clip(z, -1, 1))
    ph = np.arctan2(y, x)
    return np.array([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)])


def L_of_z(z, q, P):
    """exact azimuthal length of {phi : q_i - n(z,phi).P_i >= 0 for all i}; z array."""
    z = np.atleast_1d(np.asarray(z, float))
    keep = np.linalg.norm(P, axis=1) > 0
    q = q[keep]
    P = P[keep]
    K = len(q)
    if K == 0:
        return np.full(z.shape, TWO_PI)
    rho = np.sqrt(np.clip(1.0 - z ** 2, 0.0, None))
    R = np.hypot(P[:, 0], P[:, 1])
    phi0 = np.arctan2(P[:, 1], P[:, 0])
    rhs = q[None, :] - z[:, None] * P[None, :, 2]
    amp = rho[:, None] * R[None, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        cc = rhs / amp
    valid = (amp > 1e-300) & (np.abs(cc) < 1.0)
    ac = np.arccos(np.clip(np.where(valid, cc, 0.0), -1.0, 1.0))
    e1 = np.where(valid, np.mod(phi0[None, :] + ac, TWO_PI), 0.0)
    e2 = np.where(valid, np.mod(phi0[None, :] - ac, TWO_PI), 0.0)
    Nz = len(z)
    Eps = np.concatenate([e1, e2, np.zeros((Nz, 1)), np.full((Nz, 1), TWO_PI)], axis=1)
    Eps.sort(axis=1)
    mids = 0.5 * (Eps[:, 1:] + Eps[:, :-1])
    lens = Eps[:, 1:] - Eps[:, :-1]
    ok = np.ones(mids.shape, dtype=bool)
    for i in range(K):
        val = z[:, None] * P[i, 2] + rho[:, None] * R[i] * np.cos(mids - phi0[i])
        ok &= (val <= q[i])
    return (lens * ok).sum(1)


def breakpoints(q, P):
    keep = np.linalg.norm(P, axis=1) > 0
    q = q[keep]
    P = P[keep]
    K = len(q)
    zs = [0.0, 1.0]
    for i in range(K):
        a = P[i] @ P[i]
        b = -2 * q[i] * P[i, 2]
        c = q[i] ** 2 - (P[i, 0] ** 2 + P[i, 1] ** 2)
        if a > 0:
            # FIX (found while testing): for P_i parallel to z the quadratic is a perfect square
            # (double root q/P_z, a jump of L(z)); rounding can make disc slightly negative and drop
            # it.  Always add the vertex -b/2a and clip tiny negative discriminants.
            disc = b * b - 4 * a * c
            zs.append(-b / (2 * a))
            if disc >= -1e-12 * (b * b + abs(4 * a * c) + 1e-300):
                disc = max(disc, 0.0)
                for sgn in (-1, 1):
                    zs.append((-b + sgn * np.sqrt(disc)) / (2 * a))
    for i in range(K):
        for j in range(i + 1, K):
            Pi, Pj = P[i], P[j]
            G = np.array([[Pi @ Pi, Pi @ Pj], [Pi @ Pj, Pj @ Pj]])
            if abs(np.linalg.det(G)) < 1e-14 * max(1e-300, G[0, 0] * G[1, 1]):
                continue
            ab = np.linalg.solve(G, np.array([q[i], q[j]]))
            base = ab[0] * Pi + ab[1] * Pj
            cr = np.cross(Pi, Pj)
            rem = 1.0 - base @ base
            if rem >= 0:
                gam = np.sqrt(rem) / np.linalg.norm(cr)
                for sgn in (-1, 1):
                    zs.append(base[2] + sgn * gam * cr[2])
    zs = np.array(zs)
    zs = zs[(zs >= 0.0) & (zs <= 1.0)]
    zs = np.unique(np.round(zs, 15))
    return zs


_GL = {}


def _gl(n):
    if n not in _GL:
        t, wt = np.polynomial.legendre.leggauss(n)
        _GL[n] = (0.5 * (t + 1), 0.5 * wt)
    return _GL[n]


def mu_H_gl(q, P, n=24):
    """mu_H(B) by composite Gauss-Legendre with cosine substitution (fast)."""
    zs = breakpoints(q, P)
    t, wt = _gl(n)
    a = zs[:-1][:, None]
    b = zs[1:][:, None]
    z = a + (b - a) * (1 - np.cos(np.pi * t[None, :])) / 2
    jac = (b - a) * (np.pi / 2) * np.sin(np.pi * t[None, :])
    vals = L_of_z(z.ravel(), q, P).reshape(z.shape)
    return float((vals * jac * wt[None, :]).sum() / TWO_PI)


def mu_H_quad(q, P):
    """mu_H(B) by adaptive quad on every smooth piece (precise)."""
    zs = breakpoints(q, P)
    tot = 0.0
    err = 0.0
    for a, b in zip(zs[:-1], zs[1:]):
        if b - a <= 0:
            continue
        val, e = integrate.quad(lambda zz: L_of_z(np.array([zz]), q, P)[0], a, b,
                                limit=400, epsabs=1e-14, epsrel=1e-13)
        tot += val
        err += e
    return tot / TWO_PI, err / TWO_PI


def mu_H_mc(q, P, N, rng):
    """Monte Carlo on H (uniform: n_z ~ U[0,1], phi ~ U[0,2pi)) - crude cross-check."""
    z = rng.random(N)
    ph = rng.random(N) * TWO_PI
    rho = np.sqrt(1 - z ** 2)
    n = np.stack([rho * np.cos(ph), rho * np.sin(ph), z], 1)
    bad = np.all(q[None, :] - n @ P.T >= 0, axis=1)
    return bad.mean()


def E_frame(s):
    s1, s2, s3 = s
    return np.array([[np.sqrt(s1 / 2), 0, np.sqrt(s3 / 2)],
                     [np.sqrt(s1 / 2), 0, -np.sqrt(s3 / 2)],
                     [0, np.sqrt(s2), 0]], dtype=complex)
