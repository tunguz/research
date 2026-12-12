"""Independent numerical evaluation of the single-input bad set of the T5 rule.

Written from scratch for the K1 verification (no code from the track is imported).

Model (A1 frame picture): Schmidt amplitudes s=(s1,s2,s3), D=diag(s). One input of a
party gives a frame {v_i} with sum v_i v_i^dag = D, v_i = D^{1/2} x_i, {x_i} a rank-one
POVM (Parseval frame) of C^3. Common ray e(n) = (c(n),0) with c(n) the qubit ray of
Bloch vector n.  r_i(n) = |e^dag v_i|^2/|v_i|^2,  a(n) = (S + Delta n_z)/(2T).
The T5 rule: party P needs r_i(n) > 1 - a(n) for some i.  Bad set
B = {n in S^2 : r_i(n) <= 1 - a(n) for all i}.  Claimed bound:
mu(B) <= b5 = (s1-s2+s3) T / (s1 (2 s1 + s3)).

Here each bad condition is written directly (not through the track's slacks):
  p_i (1 + n.h_i) T <= (p_i+q_i)(2T - S - Delta n_z)
  <=>  n . g_i <= c_i,  g_i = p_i T h_i + (p_i+q_i) Delta z,  c_i = (p_i+q_i)(2T-S) - p_i T.
Measure: dA = dz dphi on S^2 (Archimedes); for each phi the set in z is computed
exactly from the roots of a sqrt(1-z^2) + b z = c, then integrated over phi.
"""
import numpy as np


def b5(s):
    s1, s2, s3 = s
    T = s1 + s2 + s3
    return (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3))


def random_isometry(K, rng):
    Z = rng.normal(size=(K, 3)) + 1j * rng.normal(size=(K, 3))
    Q, R = np.linalg.qr(Z)
    return Q


def params_to_isometry(x, K):
    Z = (x[:3 * K] + 1j * x[3 * K:]).reshape(K, 3)
    Q, R = np.linalg.qr(Z)
    return Q


def frame_vectors(M, s):
    """rows of M^H give Parseval x_i; v_i = D^{1/2} x_i. Returns array (K,3)."""
    X = np.conj(M)            # row i = conj(M[i,:]) = x_i^T
    return X * np.sqrt(np.asarray(s, float))[None, :]


def constraints(V, s):
    """Return (G, c): bad iff n.G[i] <= c[i] for all i (vectors with p=q=0 dropped)."""
    s1, s2, s3 = s
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    G, C = [], []
    for v in V:
        w1, w2, g = v
        p = abs(w1) ** 2 + abs(w2) ** 2
        q = abs(g) ** 2
        if p + q < 1e-300:
            continue
        if p > 0:
            z = np.conj(w1) * w2
            ph = np.array([2 * z.real, 2 * z.imag, abs(w1) ** 2 - abs(w2) ** 2])  # = p h
        else:
            ph = np.zeros(3)
        gi = T * ph + (p + q) * Dl * np.array([0, 0, 1.0])
        ci = (p + q) * (2 * T - S) - p * T
        G.append(gi)
        C.append(ci)
    return np.array(G), np.array(C)


def r_values(V, n):
    """r_i(n) for unit n (shape (N,3)); returns (N,K)."""
    th = np.arccos(np.clip(n[:, 2], -1, 1))
    phi = np.arctan2(n[:, 1], n[:, 0])
    c = np.stack([np.cos(th / 2), np.exp(1j * phi) * np.sin(th / 2)], axis=1)  # (N,2)
    ov = np.abs(np.conj(c) @ V[:, :2].T) ** 2          # |c^dag w_i|^2
    nv = np.sum(np.abs(V) ** 2, axis=1)
    return ov / nv[None, :]


def measure_meridian(G, C, nphi=4000):
    """Exact-in-z, trapezoid-in-phi measure of {n: n.G_i <= C_i for all i} / (4 pi)."""
    phis = (np.arange(nphi) + 0.5) * (2 * np.pi / nphi)
    cph, sph = np.cos(phis), np.sin(phis)
    K = len(C)
    a = np.outer(cph, G[:, 0]) + np.outer(sph, G[:, 1])     # (nphi,K)
    b = np.broadcast_to(G[:, 2], a.shape)
    cc = np.broadcast_to(C, a.shape)
    den = a ** 2 + b ** 2
    disc = a ** 2 + b ** 2 - cc ** 2
    ok = (disc >= 0) & (den > 1e-300)
    sq = np.sqrt(np.where(ok, disc, 0.0))
    with np.errstate(invalid='ignore', divide='ignore'):
        z1 = np.where(ok, (b * cc + np.abs(a) * sq) / np.where(den > 0, den, 1), -1.0)
        z2 = np.where(ok, (b * cc - np.abs(a) * sq) / np.where(den > 0, den, 1), -1.0)
    bp = np.concatenate([np.clip(z1, -1, 1), np.clip(z2, -1, 1),
                         -np.ones((nphi, 1)), np.ones((nphi, 1))], axis=1)
    bp.sort(axis=1)
    mid = 0.5 * (bp[:, 1:] + bp[:, :-1])                       # (nphi, 2K+1)
    lens = bp[:, 1:] - bp[:, :-1]
    rho = np.sqrt(np.clip(1 - mid ** 2, 0, None))
    # evaluate all constraints at midpoints
    val = (rho[:, :, None] * a[:, None, :] + mid[:, :, None] * b[:, None, :]) - cc[:, None, :]
    inside = np.all(val <= 0, axis=2)
    L = np.sum(lens * inside, axis=1)                          # length in z for each phi
    return float(np.mean(L) / 2.0)                             # (1/4pi) * 2pi * mean(L)


def fib_sphere(N):
    i = np.arange(N) + 0.5
    z = 1 - 2 * i / N
    phi = np.pi * (1 + 5 ** 0.5) * i
    r = np.sqrt(1 - z ** 2)
    return np.stack([r * np.cos(phi), r * np.sin(phi), z], axis=1)


def measure_fib_direct(V, s, N=400000, pts=None):
    """Monte-Carlo-free lattice estimate using r_i directly (independent of the g_i rewrite)."""
    s1, s2, s3 = s
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    n = fib_sphere(N) if pts is None else pts
    r = r_values(V, n)
    a = (S + Dl * n[:, 2]) / (2 * T)
    bad = np.all(r <= (1 - a)[:, None], axis=1)
    return float(np.mean(bad))


def L_of_phi(G, C, phi):
    """Exact length in z of {n.G_i <= C_i for all i} on the meridian at azimuth phi."""
    a = G[:, 0] * np.cos(phi) + G[:, 1] * np.sin(phi)
    b = G[:, 2]
    den = a ** 2 + b ** 2
    disc = den - C ** 2
    bps = [-1.0, 1.0]
    for ai, bi, ci, di, ds in zip(a, b, C, den, disc):
        if ds >= 0 and di > 0:
            sq = np.sqrt(ds)
            for z in ((bi * ci + abs(ai) * sq) / di, (bi * ci - abs(ai) * sq) / di):
                if -1 < z < 1:
                    bps.append(z)
    bps = np.sort(np.array(bps))
    mid = 0.5 * (bps[1:] + bps[:-1])
    lens = bps[1:] - bps[:-1]
    rho = np.sqrt(np.clip(1 - mid ** 2, 0, None))
    val = rho[:, None] * a[None, :] + mid[:, None] * b[None, :] - C[None, :]
    inside = np.all(val <= 0, axis=1)
    return float(np.sum(lens[inside]))


def measure_quad(G, C, pieces=256, epsabs=1e-13):
    """Adaptive quadrature (scipy quad) of L(phi) over [0,2pi], split into pieces; /(4pi)."""
    from scipy.integrate import quad
    edges = np.linspace(0, 2 * np.pi, pieces + 1)
    tot, err = 0.0, 0.0
    for lo, hi in zip(edges[:-1], edges[1:]):
        v, e = quad(lambda p: L_of_phi(G, C, p), lo, hi, epsabs=epsabs / pieces, epsrel=1e-12, limit=200)
        tot += v
        err += e
    return tot / (4 * np.pi), err / (4 * np.pi)
