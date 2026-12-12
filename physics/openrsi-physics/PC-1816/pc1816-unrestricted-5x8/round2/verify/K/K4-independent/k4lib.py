#!/usr/bin/env python3
"""K4 independent verification library (written from the proof text in results.json, not from the
track's code).

Conventions (proof, Step 1): D = diag(s1,s2,s3); a frame is a list of rows v_i = (w_i, gamma_i) in C^3.
For n on S^2, e(n) = (c(n), 0) with c(n) the qubit ray of Bloch vector n;
r_i(n) = |e(n)^dag v_i|^2 / |v_i|^2.  Bad set for a threshold theta(n) = th0 - th1 n_z:
B = {n in domain : r_i(n) <= theta(n) for all i};  domain = north hemisphere H (n_z >= 0) or S^2.
Normalised measure: area/(2 pi) on H, area/(4 pi) on S^2.

Method (independent of the track's meridian quadrature): each condition r_i(n) > theta(n) is
n.K_i > a_i (a spherical cap).  The bad area is integrated over LATITUDES z (Archimedes dA = dz dphi):
on each latitude the good set is a union of arcs whose union length is computed exactly; the z-axis is
split at every combinatorial breakpoint (z-extremes of each boundary circle = arc births/deaths and
z-coordinates of all pairwise boundary-circle intersections = endpoint crossings), and on each piece a
cosine substitution (removes sqrt endpoint singularities) + Gauss-Legendre is used.
"""
import numpy as np

RULES = ('symH', 'symF', 'asymH', 'asymF', 'pdF', 'pdH')
TWO_PI = 2 * np.pi


def bound(rule, s):
    s1, s2, s3 = (float(x) for x in s)
    Dl, T = s1 - s2, s1 + s2 + s3
    return {'symH': s3 / s1,
            'symF': (s3 + Dl) / (2 * s1),
            'asymH': 2 * s3 / s1,
            'asymF': (s1 - s2 + s3) / s1,
            'pdF': (s3 + Dl) * T / (s1 * (2 * s1 + s3)),     # = 2(s3+Delta)/Q, Q = 2 s1(2s1+s3)/T
            'pdH': 2 * s3 * T / (s1 * (2 * s1 + s3))}[rule]   # = 4 s3/Q


def is_hemi(rule):
    return rule.endswith('H')


def theta_coeffs(rule, s):
    """theta(n) = th0 - th1 n_z."""
    s1, s2, s3 = (float(x) for x in s)
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    if rule in ('symH', 'symF'):
        return 0.5, 0.0
    if rule == 'asymH':
        return 1 - S / (2 * T), 0.0
    if rule == 'asymF':
        return 1 - s2 / T, 0.0
    if rule in ('pdF', 'pdH'):
        return 1 - S / (2 * T), Dl / (2 * T)
    raise ValueError(rule)


def auto_threshold(s, nz):
    """a(n) = (S + Delta n_z)/(2T): every frame has an outcome with r >= a(n)."""
    s1, s2, s3 = (float(x) for x in s)
    return (s1 + s2 + (s1 - s2) * nz) / (2 * (s1 + s2 + s3))


# ------------------------------------------------------------------ direct evaluation (definitions)
def qubit_rays(n):
    n = np.atleast_2d(n)
    th = np.arccos(np.clip(n[:, 2], -1, 1))
    ph = np.arctan2(n[:, 1], n[:, 0])
    return np.stack([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)], axis=1)   # (M,2)


def r_direct(V, n):
    """r_i(n) computed straight from the definition |e^dag v|^2/|v|^2; returns (M, N)."""
    c = qubit_rays(n)                       # e = (c1, c2, 0)
    ov = np.abs(np.conj(c) @ V[:, :2].T) ** 2     # e^dag v = conj(c1) v1 + conj(c2) v2
    return ov / np.sum(np.abs(V) ** 2, axis=1)[None, :]


def uniform_points(M, hemi, rng):
    z = rng.uniform(0 if hemi else -1, 1, size=M)
    ph = rng.uniform(0, TWO_PI, size=M)
    rr = np.sqrt(1 - z ** 2)
    return np.stack([rr * np.cos(ph), rr * np.sin(ph), z], axis=1)


def bad_measure_mc(V, rule, s, M, rng):
    n = uniform_points(M, is_hemi(rule), rng)
    th0, th1 = theta_coeffs(rule, s)
    r = r_direct(V, n)
    bad = np.all(r <= (th0 - th1 * n[:, 2])[:, None], axis=1)
    return bad.mean(), np.sqrt(bad.mean() * (1 - bad.mean()) / M)


# ------------------------------------------------------------------ caps
def caps(V, rule, s):
    """good_i  <=>  p(1+n.h)/2 > (th0 - th1 n_z)(p+q)  <=>  n.K_i > a_i."""
    th0, th1 = theta_coeffs(rule, s)
    w1, w2 = V[:, 0], V[:, 1]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    ph = np.stack([2 * np.real(np.conj(w1) * w2), 2 * np.imag(np.conj(w1) * w2),
                   np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)       # p * Bloch vector of w
    q = np.abs(V[:, 2]) ** 2
    K = ph / 2
    K[:, 2] += th1 * (p + q)
    a = th0 * (p + q) - p / 2
    return K, a


def _bad_len(z, K, a):
    """length (in phi) of the bad set on latitude z (vectorised over z)."""
    rho = np.sqrt(np.clip(1 - z ** 2, 0, None))
    R = np.hypot(K[:, 0], K[:, 1])
    phi0 = np.arctan2(K[:, 1], K[:, 0])
    num = a[None, :] - z[:, None] * K[None, :, 2]
    den = rho[:, None] * R[None, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        gam = np.where(den > 0, num / np.where(den > 0, den, 1), 0.0)
    pos_den = den > 0
    full = (~pos_den & (num < 0)) | (pos_den & (gam <= -1))
    none = (~pos_den & (num >= 0)) | (pos_den & (gam >= 1))
    w = np.arccos(np.clip(gam, -1, 1))
    w = np.where(full, np.pi, np.where(none, 0.0, w))
    start = np.mod(phi0[None, :] - w, TWO_PI)
    end = start + 2 * w
    wrap = end > TWO_PI
    i1s, i1e = start, np.where(wrap, TWO_PI, end)
    i2s, i2e = np.zeros_like(start), np.where(wrap, end - TWO_PI, 0.0)
    Ss = np.concatenate([i1s, i2s], axis=1)
    Es = np.concatenate([i1e, i2e], axis=1)
    pos = np.concatenate([Ss, Es], axis=1)
    C2 = Ss.shape[1]
    inc = np.concatenate([np.ones(C2), -np.ones(C2)])
    order = np.argsort(pos, axis=1)
    pos_s = np.take_along_axis(pos, order, axis=1)
    cov = np.cumsum(inc[order], axis=1)
    seg = np.diff(pos_s, axis=1)
    covered = np.sum(seg * (cov[:, :-1] > 0.5), axis=1)
    return TWO_PI - covered


_GL = {}


def _gl(n):
    if n not in _GL:
        x, w = np.polynomial.legendre.leggauss(n)
        _GL[n] = ((x + 1) / 2, w / 2)
    return _GL[n]


def breakpoints(K, a, zlo):
    Kn = np.linalg.norm(K, axis=1)
    bps = [zlo, 1.0]
    use = []
    for i in range(len(a)):
        if Kn[i] <= 1e-300:
            continue
        c = a[i] / Kn[i]
        if abs(c) >= 1:
            continue
        k = K[i] / Kn[i]
        thk = np.arccos(np.clip(k[2], -1, 1))
        al = np.arccos(c)
        bps.append(np.cos(abs(thk - al)))
        bps.append(np.cos(min(thk + al, TWO_PI - thk - al)))
        use.append((k, c))
    for i in range(len(use)):
        for j in range(i + 1, len(use)):
            ki, ci = use[i]
            kj, cj = use[j]
            g = float(ki @ kj)
            den = 1 - g * g
            if den < 1e-15:
                continue
            x = (ci - cj * g) / den
            y = (cj - ci * g) / den
            n0 = x * ki + y * kj
            t2 = (1 - n0 @ n0) / den
            if t2 < 0:
                continue
            cr = np.cross(ki, kj)
            t = np.sqrt(t2)
            bps.append(n0[2] + t * cr[2])
            bps.append(n0[2] - t * cr[2])
    b = np.unique(np.clip(np.array(bps, dtype=float), zlo, 1.0))
    return b


def bad_area(K, a, zlo, nG=24):
    """area of {n in S^2, n_z >= zlo : n.K_i <= a_i for all i}."""
    Kn = np.linalg.norm(K, axis=1)
    # a cap with K=0 and a<0 is good everywhere; a cap with c <= -1 is good everywhere except a null set
    for i in range(len(a)):
        if Kn[i] <= 1e-300:
            if a[i] < 0:
                return 0.0
        elif a[i] / Kn[i] <= -1:
            return 0.0
    b = breakpoints(K, a, zlo)
    u, wu = _gl(nG)
    za, zb = b[:-1], b[1:]
    keep = zb - za > 1e-16
    za, zb = za[keep], zb[keep]
    if len(za) == 0:
        return 0.0
    half = (zb - za)[:, None] / 2
    z = (za + zb)[:, None] / 2 - half * np.cos(np.pi * u)[None, :]
    wz = half * np.pi * np.sin(np.pi * u)[None, :] * wu[None, :]
    L = _bad_len(z.ravel(), K, a).reshape(z.shape)
    return float(np.sum(wz * L))


def bad_measure(V, rule, s, nG=24):
    K, a = caps(V, rule, s)
    hemi = is_hemi(rule)
    A = bad_area(K, a, 0.0 if hemi else -1.0, nG)
    return A / (TWO_PI if hemi else 2 * TWO_PI)


def ratio(V, rule, s, nG=24):
    return bad_measure(V, rule, s, nG) / bound(rule, s)


# ------------------------------------------------------------------ frames
def haar_isometry(N, d, rng):
    Z = rng.normal(size=(N, d)) + 1j * rng.normal(size=(N, d))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))[None, :]


def genuine_frame(N, s, rng):
    """rank-one POVM with N outcomes (N=3: orthonormal basis), filtered: v_i = D^1/2 conj(Q_i)."""
    Q = haar_isometry(N, 3, rng)
    V = np.sqrt(np.asarray(s, float))[None, :] * np.conj(Q)
    return V


def resolves(V, s, tol=1e-10):
    M = V.T @ np.conj(V)          # sum_i v_i v_i^dag  (entries (a,b) = sum_i v_ia conj(v_ib))
    return np.allclose(M, np.diag(np.asarray(s, float)), atol=tol)


def relaxed_frame(K, s, rng, conc=None):
    """top block from a K x 2 isometry (sum w w^dag = diag(s1,s2) exactly), q_i >= 0 with sum q = s3
    (cross terms not enforced: the proof only uses these marginal facts, so the bound must hold here too)."""
    s = np.asarray(s, float)
    Q = haar_isometry(K, 2, rng)
    W = Q * np.sqrt(s[:2])[None, :]
    if conc is None:
        conc = 10 ** rng.uniform(-1, 1)
    q = s[2] * rng.dirichlet(np.full(K, conc))
    return np.concatenate([W, np.sqrt(q)[:, None]], axis=1)


def relaxed_from_params(x, K, s):
    s = np.asarray(s, float)
    Z = (x[:2 * K] + 1j * x[2 * K:4 * K]).reshape(K, 2)
    Q, R = np.linalg.qr(Z)
    W = Q * np.sqrt(s[:2])[None, :]
    t = x[4 * K:5 * K]
    e = np.exp(t - t.max())
    q = s[2] * e / e.sum()
    return np.concatenate([W, np.sqrt(q)[:, None]], axis=1)


def doubled(Vrel):
    """genuine frame (resolves D exactly) with the same bad sets: rows (w, +-gamma)/sqrt 2."""
    rows = []
    for v in Vrel:
        rows.append(np.array([v[0], v[1], v[2]]) / np.sqrt(2))
        rows.append(np.array([v[0], v[1], -v[2]]) / np.sqrt(2))
    return np.array(rows)


def frame_E(s):
    return np.array([[np.sqrt(s[0] / 2), 0, np.sqrt(s[2] / 2)], [np.sqrt(s[0] / 2), 0, -np.sqrt(s[2] / 2)],
                     [0, np.sqrt(s[1]), 0]], dtype=complex)


def frame_Ep(s):
    return np.array([[np.sqrt(s[0]), 0, 0], [0, np.sqrt(s[1] / 2), np.sqrt(s[2] / 2)],
                     [0, np.sqrt(s[1] / 2), -np.sqrt(s[2] / 2)]], dtype=complex)


def symmetry_rotate(V, s, rng):
    """random symmetry of D: diagonal phases, plus U(2) on the top block when s1 = s2."""
    V = V * np.exp(1j * rng.uniform(0, TWO_PI, size=3))[None, :]
    if abs(s[0] - s[1]) < 1e-15:
        U = haar_isometry(2, 2, rng)
        V = np.concatenate([V[:, :2] @ U.T, V[:, 2:]], axis=1)
    return V
