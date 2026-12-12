#!/usr/bin/env python3
"""K2 adversarial verification (independent re-implementation, NUMERICAL).

Bad set of one input at threshold 1/2 on the north hemisphere H = {n_z >= 0}:
    B = {n in H : n.h_i <= t_i for every outcome i with p_i > 0},  t_i = q_i / p_i,
where v_i = (w_i, gamma_i), p_i = |w_i|^2, q_i = |gamma_i|^2, h_i = Bloch vector of w_i/|w_i|.
(r_i(n) = p_i (1 + n.h_i) / (2 (p_i + q_i)) <= 1/2  <=>  n.h_i <= t_i.)

Measure: Archimedes, dA = dz dphi on the sphere, so on H mu_H(B) = (1/2pi) int dphi L(phi) with
L(phi) the z-length of B on the meridian of azimuth phi.  On that meridian n.h_i = rho b_i + z c_i,
rho = sqrt(1-z^2), b_i = h_ix cos phi + h_iy sin phi, c_i = h_iz.  The boundary points solve
(b^2+c^2) z^2 - 2 t c z + (t^2 - b^2) = 0 (squared equation; spurious roots only add breakpoints),
so L(phi) is computed exactly in z; only the phi-integral is a midpoint rule.
Written independently of the track's core.py (different parametrisation: z instead of the polar angle).
"""
import numpy as np


def frame_data(V):
    """(p, h, q) of the rows of V (rows = filtered vectors in C^3)."""
    w1, w2 = V[:, 0], V[:, 1]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    hv = np.stack([2 * np.real(np.conj(w1) * w2), 2 * np.imag(np.conj(w1) * w2),
                   np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    q = np.abs(V[:, 2]) ** 2
    keep = p > 1e-300
    h = hv[keep] / p[keep][:, None]
    return p[keep], h, q[keep], float(np.sum(q[~keep]))


def r_overlap(V, n):
    """r_i(n) = |e(n)^dag v_i|^2/|v_i|^2 computed directly from the qubit ray (independent of Bloch algebra)."""
    th = np.arccos(np.clip(n[2], -1, 1))
    ph = np.arctan2(n[1], n[0])
    e = np.array([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2), 0.0])
    return np.abs(V @ e.conj()) ** 2 / np.sum(np.abs(V) ** 2, axis=1)


def meridian_pieces(p, h, t, phis):
    """For each azimuth: sorted breakpoints in z in [0,1] and a bad-indicator per sub-interval."""
    K = len(p)
    cph, sph = np.cos(phis), np.sin(phis)
    b = np.outer(cph, h[:, 0]) + np.outer(sph, h[:, 1])          # (N, K)
    c = np.broadcast_to(h[:, 2], b.shape)
    tt = np.broadcast_to(t, b.shape)
    a2 = b ** 2 + c ** 2
    disc = b ** 2 * (a2 - tt ** 2)
    sq = np.sqrt(np.clip(disc, 0, None))
    with np.errstate(divide='ignore', invalid='ignore'):
        z1 = (tt * c + sq) / a2
        z2 = (tt * c - sq) / a2
    valid = (disc >= 0) & (a2 > 1e-300)
    N = len(phis)
    br = np.full((N, 2 * K + 2), np.nan)
    br[:, 0], br[:, 1] = 0.0, 1.0
    for j, zz in enumerate((z1, z2)):
        zz = np.where(valid & (zz > 0) & (zz < 1), zz, np.nan)
        br[:, 2 + j * K: 2 + (j + 1) * K] = zz
    br = np.sort(br, axis=1)          # nan go last
    # replace nan by 1.0 (zero-length pieces)
    br = np.where(np.isnan(br), 1.0, br)
    mid = 0.5 * (br[:, :-1] + br[:, 1:])                           # (N, 2K+1)
    rho = np.sqrt(np.clip(1 - mid ** 2, 0, None))
    f = rho[:, :, None] * b[:, None, :] + mid[:, :, None] * c[:, None, :] - tt[:, None, :]
    bad = np.all(f <= 0, axis=2)
    return br, bad, b, c


def bad_measure_H(p, h, t, Nphi=4000, offset=0.5):
    phis = (np.arange(Nphi) + offset) * 2 * np.pi / Nphi
    br, bad, _, _ = meridian_pieces(p, h, t, phis)
    L = np.sum((br[:, 1:] - br[:, :-1]) * bad, axis=1)
    return float(np.mean(L))


def _int_rho(z):
    return 0.5 * (z * np.sqrt(np.clip(1 - z * z, 0, None)) + np.arcsin(np.clip(z, -1, 1)))


def integrals_on_B(p, h, t, Nphi=4000):
    """Area A of B (in H) and int_B d_i dA for all i, int_B n_z dA (exact in z, midpoint in phi)."""
    phis = (np.arange(Nphi) + 0.5) * 2 * np.pi / Nphi
    br, bad, b, c = meridian_pieces(p, h, t, phis)
    z0, z1 = br[:, :-1], br[:, 1:]
    dz = (z1 - z0) * bad
    Irho = (_int_rho(z1) - _int_rho(z0)) * bad
    Iz = 0.5 * (z1 ** 2 - z0 ** 2) * bad
    dphi = 2 * np.pi / Nphi
    A = np.sum(dz) * dphi
    Inz = np.sum(Iz) * dphi
    # d_i = t_i - (rho b_i + z c_i)
    Id = np.array([np.sum(t[i] * dz - b[:, i][:, None] * Irho - c[:, i][:, None] * Iz) * dphi
                   for i in range(len(p))])
    return A, Id, Inz


# ---------------------------------------------------------------- frame families
def rank1_povm_frame(X, K, s, party='B'):
    """complete family of rank-one POVMs with K outcomes: rows a_i of a K x 3 isometry; u_i = D^1/2 a_i
    (Bob) or D^1/2 conj(a_i) (Alice)."""
    Z = (X[:3 * K] + 1j * X[3 * K:6 * K]).reshape(K, 3)
    Qm, _ = np.linalg.qr(Z)
    a = Qm[:, :3]
    if party == 'A':
        a = a.conj()
    return np.sqrt(np.asarray(s, float))[None, :] * a


def relaxed_data(X, K, s):
    """relaxed data family (superset of realisable frames): w_i rows of diag(sqrt s1, sqrt s2) applied to a
    K x 2 isometry (so sum w w^dag = diag(s1,s2)), q = s3 * softmax(theta) (sum q = s3); no off-diagonal
    constraint (realisable anyway by the doubling trick, and the proof does not use it)."""
    Z = (X[:2 * K] + 1j * X[2 * K:4 * K]).reshape(K, 2)
    Qm, _ = np.linalg.qr(Z)
    W = Qm[:, :2] * np.sqrt(np.asarray(s[:2], float))[None, :]
    th = X[4 * K:5 * K]
    e = np.exp(th - th.max())
    q = s[2] * e / e.sum()
    V = np.concatenate([W, np.sqrt(q)[:, None]], axis=1)
    return V


def data_from_V(V):
    p, h, q, q0 = frame_data(V)
    return p, h, q / p, q0


def E_frame(s):
    s1, s2, s3 = s
    return np.array([[np.sqrt(s1 / 2), 0, np.sqrt(s3 / 2)], [np.sqrt(s1 / 2), 0, -np.sqrt(s3 / 2)],
                     [0, np.sqrt(s2), 0]], dtype=complex)
