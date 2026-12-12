#!/usr/bin/env python3
"""K5 stress test: independent evaluator of the pdF bad-set measure (written from scratch, does not import
track K's core.py).

Setting (track K proof, Step 1 and Step 4d): Schmidt amplitudes s1>=s2>=s3, S=s1+s2, Delta=s1-s2, T=s1+s2+s3.
A filtered frame of one input is a list of rows v_i=(w_i,gamma_i) in C^3 with sum v_i v_i^dag = diag(s).
Common ray e(n)=(c(n),0), c(n) the qubit ray with Bloch vector n.  r_i(n)=|e(n)^dag v_i|^2/|v_i|^2.
Rule pdF: theta(n) = 1 - (S + Delta n_z)/(2T); bad set B = {n : r_i(n) <= theta(n) for every i};
measure = normalised uniform measure on the whole sphere.

Exact-ish evaluation by z-slices (Archimedes: dA = dz dphi): on the circle n_z = z every condition reads
a_i(z) + b_i(z) cos(phi - phi_i) <= 0, i.e. an arc of azimuths; the bad length L(z) is the length of the
intersection of these arcs (closed form per slice).  measure = (1/4pi) int L(z) dz, midpoint rule with
adaptive refinement of slices next to jumps of L.  (Track K integrates along meridians instead.)
"""
import numpy as np


def spec(s):
    s1, s2, s3 = (float(x) for x in s)
    return s1, s2, s3, s1 + s2, s1 - s2, s1 + s2 + s3


def qubit_ray(n):
    n = np.asarray(n, dtype=float)
    n = n / np.linalg.norm(n)
    th = np.arccos(np.clip(n[2], -1, 1))
    ph = np.arctan2(n[1], n[0])
    return np.array([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)])


def frame_from_data(items, s, check=True):
    """items: list of (p, h, q) with h a unit 3-vector; doubling trick (w, +-sqrt q)/sqrt2.
    The frame resolves diag(s) iff sum p = s1+s2, sum p h = (s1-s2) z, sum q = s3."""
    rows = []
    for p, h, q in items:
        w = np.sqrt(p) * qubit_ray(h)
        rows.append(np.concatenate([w, [np.sqrt(q)]]) / np.sqrt(2))
        rows.append(np.concatenate([w, [-np.sqrt(q)]]) / np.sqrt(2))
    V = np.array(rows)
    if check:
        M = V.T @ V.conj()
        assert np.allclose(M, np.diag(np.asarray(s, dtype=float)), atol=1e-10), M
    return V


def frame_data(V):
    """(p_i, P_i = p_i h_i, q_i) computed from frame rows (only rows with p_i > 0 matter: r_i = 0 otherwise)."""
    w1, w2, g = V[:, 0], V[:, 1], V[:, 2]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    X = np.conj(w1) * w2
    P = np.stack([2 * X.real, 2 * X.imag, np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    q = np.abs(g) ** 2
    keep = p > 1e-300
    return p[keep], P[keep], q[keep]


def r_direct(V, n):
    """r_i(n) computed directly from the vectors (no Bloch formula): rows of V, one n."""
    e = np.concatenate([qubit_ray(n), [0.0]])
    num = np.abs(V @ e.conj()) ** 2
    return num / np.sum(np.abs(V) ** 2, axis=1)


def theta(s, z):
    s1, s2, s3, S, Dl, T = spec(s)
    return 1 - (S + Dl * z) / (2 * T)


def _slice_lengths(p, P, q, s, z):
    """Bad azimuth length L(z) for an array of z."""
    z = np.asarray(z, dtype=float)
    rho = np.sqrt(np.clip(1 - z ** 2, 0, None))
    th2 = 2 * theta(s, z)                                     # (Nz,)
    a = p[None, :] + P[None, :, 2] * z[:, None] - th2[:, None] * (p + q)[None, :]   # (Nz,K)
    bperp = np.hypot(P[:, 0], P[:, 1])                        # (K,)
    b = rho[:, None] * bperp[None, :]
    phic = np.arctan2(P[:, 1], P[:, 0]) + np.pi               # arc centre (opposite to h_perp)
    Nz, K = a.shape
    allphi = np.zeros((Nz, K), dtype=bool)
    none = np.zeros((Nz, K), dtype=bool)
    hw = np.zeros((Nz, K))
    small = b <= 1e-15
    allphi |= small & (a <= 0)
    none |= small & (a > 0)
    with np.errstate(divide='ignore', invalid='ignore'):
        x = np.where(small, 0.0, -a / np.where(small, 1.0, b))
    allphi |= (~small) & (x >= 1)
    none |= (~small) & (x < -1)
    arc = (~small) & (x < 1) & (x >= -1)
    hw[arc] = np.pi - np.arccos(np.clip(x[arc], -1, 1))      # half-width of the bad arc
    L = np.zeros(Nz)
    anynone = none.any(axis=1)
    for j in np.nonzero(~anynone)[0]:
        idx = np.nonzero(arc[j])[0]
        if idx.size == 0:
            L[j] = 2 * np.pi
            continue
        c, w = phic[idx], hw[j, idx]
        ends = np.concatenate([c - w, c + w]) % (2 * np.pi)
        ends = np.unique(np.concatenate([ends, [0.0, 2 * np.pi]]))
        mids = (ends[:-1] + ends[1:]) / 2
        d = np.abs(((mids[:, None] - c[None, :] + np.pi) % (2 * np.pi)) - np.pi)
        inside = np.all(d <= w[None, :] + 1e-15, axis=1)
        L[j] = np.sum((ends[1:] - ends[:-1])[inside])
    return L


def exact_measure(p, P, q, s, Nz=20000, refine=400):
    """(1/4pi) int_{-1}^{1} L(z) dz; midpoint rule on Nz slices, slices next to a jump of L re-integrated
    with `refine` sub-slices."""
    edges = np.linspace(-1, 1, Nz + 1)
    mids = (edges[:-1] + edges[1:]) / 2
    L = _slice_lengths(p, P, q, s, mids)
    dz = 2.0 / Nz
    contrib = L * dz
    jump = np.zeros(Nz, dtype=bool)
    dL = np.abs(np.diff(L))
    big = dL > 1e-3 * 2 * np.pi
    jump[:-1] |= big
    jump[1:] |= big
    jump[0] = jump[-1] = True
    for j in np.nonzero(jump)[0]:
        sub = np.linspace(edges[j], edges[j + 1], refine + 1)
        sm = (sub[:-1] + sub[1:]) / 2
        contrib[j] = np.sum(_slice_lengths(p, P, q, s, sm)) * (dz / refine)
    return float(np.sum(contrib) / (4 * np.pi))


def fib_grid(N, rotate=0.0, tilt=None):
    k = np.arange(N)
    z = -1 + (2 * k + 1) / N
    ph = rotate + np.pi * (3 - np.sqrt(5)) * k
    r = np.sqrt(np.clip(1 - z ** 2, 0, None))
    G = np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)
    return G


def grid_measure(p, P, q, s, G):
    r = (p[None, :] + G @ P.T) / (2 * (p + q)[None, :])
    return float(np.mean(r.max(axis=1) <= theta(s, G[:, 2])))


def band_value(s, lam=0.0):
    """Closed form for the band frame (s1, +z, lam s3), (s2, -z, (1-lam) s3)."""
    s1, s2, s3, S, Dl, T = spec(s)
    t1, t2 = lam * s3 / s1, (1 - lam) * s3 / s2
    a1 = (S + 2 * s3) * (1 + t1) / T - 1
    b1 = Dl * (1 + t1) / T
    a2 = (S + 2 * s3) * (1 + t2) / T - 1
    b2 = Dl * (1 + t2) / T
    zhi = min(a1 / (1 + b1), 1.0)
    zlo = max(-a2 / (1 - b2), -1.0)
    return max(0.0, (zhi - zlo) / 2)


def pdF_bound(s):
    s1, s2, s3, S, Dl, T = spec(s)
    return (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3))
