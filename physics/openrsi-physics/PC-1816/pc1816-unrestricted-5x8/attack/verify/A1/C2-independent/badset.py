"""Independent numerical machinery for the C2 check (written from scratch; does not
import the track's code).

Frame model: a rank-one POVM {alpha_i alpha_i^dag} on C^3 (sum = I), state with Schmidt
AMPLITUDES s = (s1, s2, s3), D = diag(s).  Filtered vectors v_i = D^{1/2} conj(alpha_i)
(Alice) or D^{1/2} beta_i (Bob); sum_i v_i v_i^dag = D.

For a unit Bloch vector n (northern hemisphere n_z >= 0) and qubit ray c(n),
e = (c(n), 0) in C^3.  Outcome i is a strict majority iff |e^dag v_i|^2 > |v_i|^2 / 2.
Reduction (to be tested, not assumed, in the Monte Carlo path):  iff  n.h_i > t_i := q_i/p_i.

Two independent ways to get the hemisphere probability b of the bad set
B = {n in H : no outcome is a strict majority}:
  * semi_analytic_bad(): for each azimuth phi, exact root-finding of every boundary
    p_i n.h_i = q_i in the polar angle, exact z-length of the bad set, then a periodic
    midpoint rule in phi (uses the Bloch reduction + Archimedes' dA = dz dphi);
  * mc_bad(): Gaussian-normalised sample points (no Archimedes), the overlap test done
    directly in C^3 with e = (c(n), 0) (no Bloch reduction).
"""
import numpy as np


def random_povm(k, rng):
    """k-outcome rank-one POVM on C^3: columns of (M M^dag)^{-1/2} M."""
    M = rng.normal(size=(3, k)) + 1j * rng.normal(size=(3, k))
    return isometrize(M)


def isometrize(M):
    H = M @ M.conj().T
    w, U = np.linalg.eigh(H)
    Hm12 = (U * (1.0 / np.sqrt(w))) @ U.conj().T
    return Hm12 @ M          # rows orthonormal: A A^dag = I, columns = alpha_i


def filtered_frame(A, s):
    """v_i = D^{1/2} conj(alpha_i), returned as rows (k, 3)."""
    return (np.sqrt(np.asarray(s, float))[:, None] * A.conj()).T


def frame_data(V):
    """p_i = |(v1,v2)|^2, q_i = |v3|^2, unit Bloch vectors h_i of (v1, v2) (rows)."""
    w1, w2 = V[:, 0], V[:, 1]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    q = np.abs(V[:, 2]) ** 2
    P = np.stack([2 * np.real(np.conj(w1) * w2), 2 * np.imag(np.conj(w1) * w2),
                  np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    with np.errstate(invalid="ignore", divide="ignore"):
        h = P / p[:, None]
    return p, q, h, P


def semi_analytic_bad(p, q, h, nphi=4096, ptol=1e-300):
    """Hemisphere probability of {n : n.h_i <= q_i/p_i for all i with p_i > 0}."""
    keep = p > ptol
    if not np.any(keep):
        return 1.0
    H = h[keep]
    T = q[keep] / p[keep]
    return semi_analytic_region(H, T, nphi)


def semi_analytic_region(H, T, nphi=4096):
    """Hemisphere probability of {n in H+ : n.H_i <= T_i for all i} (T_i >= 0 or any)."""
    H = np.asarray(H, float)
    T = np.asarray(T, float)
    k = H.shape[0]
    phi = (np.arange(nphi) + 0.5) * (2 * np.pi / nphi)
    a = np.cos(phi)[:, None] * H[None, :, 0] + np.sin(phi)[:, None] * H[None, :, 1]   # (N,k)
    bz = np.broadcast_to(H[None, :, 2], a.shape)
    R = np.hypot(a, bz)
    delta = np.arctan2(bz, a)               # n.H = R sin(theta + delta)
    TT = np.broadcast_to(T[None, :], a.shape)
    has = R > np.abs(TT)
    with np.errstate(invalid="ignore", divide="ignore"):
        asn = np.arcsin(np.clip(TT / np.where(R > 0, R, 1.0), -1, 1))
    r1 = np.mod(asn - delta, 2 * np.pi)
    r2 = np.mod(np.pi - asn - delta, 2 * np.pi)
    half = np.pi / 2
    r1 = np.where(has & (r1 > 0) & (r1 < half), r1, half)
    r2 = np.where(has & (r2 > 0) & (r2 < half), r2, half)
    N = nphi
    bp = np.concatenate([np.zeros((N, 1)), np.full((N, 1), half), r1, r2], axis=1)
    bp.sort(axis=1)
    left, right = bp[:, :-1], bp[:, 1:]
    mid = 0.5 * (left + right)                                  # (N, 2k+1)
    f = a[:, None, :] * np.sin(mid)[:, :, None] + bz[:, None, :] * np.cos(mid)[:, :, None]
    bad = np.all(f <= TT[:, None, :], axis=2)                   # (N, 2k+1)
    L = np.sum(np.where(bad, np.cos(left) - np.cos(right), 0.0), axis=1)
    return float(np.mean(L))


def hemisphere_points(npts, rng):
    X = rng.normal(size=(npts, 3))
    X /= np.linalg.norm(X, axis=1)[:, None]
    X[:, 2] = np.abs(X[:, 2])
    return X


def qubit_rays(n):
    """c(n) with Bloch vector n (rows)."""
    th = np.arccos(np.clip(n[:, 2], -1, 1))
    ph = np.arctan2(n[:, 1], n[:, 0])
    return np.stack([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)], axis=1)


def majority_matrix(V, npts_rays):
    """(npts, k) boolean: |e^dag v_i|^2 > |v_i|^2/2 with e=(c(n),0), computed in C^3."""
    c = npts_rays
    ov = np.abs(np.conj(c[:, 0])[:, None] * V[None, :, 0] + np.conj(c[:, 1])[:, None] * V[None, :, 1]) ** 2
    nrm = np.sum(np.abs(V) ** 2, axis=1)
    return 2 * ov > nrm[None, :]


def mc_bad(V, rays):
    M = majority_matrix(V, rays)
    return float(np.mean(~np.any(M, axis=1)))


def extremal_z_frame(s):
    """Frame (sqrt(s1/2),0,+-sqrt(s3/2)), (0,sqrt(s2),0): bad set {n_z <= s3/s1}."""
    s1, s2, s3 = s
    V = np.array([[np.sqrt(s1 / 2), 0, np.sqrt(s3 / 2)],
                  [np.sqrt(s1 / 2), 0, -np.sqrt(s3 / 2)],
                  [0, np.sqrt(s2), 0]], dtype=complex)
    return V


def frame_to_povm(V, s):
    """alpha_i = conj(D^{-1/2} v_i) as columns of a 3 x k matrix."""
    return (V / np.sqrt(np.asarray(s, float))[None, :]).conj().T
