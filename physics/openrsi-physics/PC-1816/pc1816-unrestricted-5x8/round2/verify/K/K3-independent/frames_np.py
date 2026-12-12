"""Own numpy helpers for the K3 re-check (independent of track-K core.py).

Overlaps are computed DIRECTLY as |e^dag v|^2 / |v|^2 with e the common ray, never via the Bloch formula.
Spectrum s = (s, s, s3) with s1 = s2 (D = diag(s, s, s3)).
"""
import numpy as np


def su2_z_to(alpha):
    """U in SU(2) (top block) with U sigma_z U^dag = cos(alpha) sigma_x + sin(alpha) sigma_y."""
    ca, sa = np.cos(alpha), np.sin(alpha)
    return np.array([[1, -ca + 1j * sa], [ca + 1j * sa, 1]], dtype=complex) / np.sqrt(2)


def embed(U):
    M = np.eye(3, dtype=complex)
    M[:2, :2] = U
    return M


def sym_Ep(s, s3):
    """symmetric E' (4-outcome rank-one POVM frame), rows are frame vectors v_i, sum v v^dag = diag(s,s,s3)."""
    a, b = np.sqrt(s), np.sqrt(s3)
    return np.array([[a / np.sqrt(2), 0, b / 2], [a / np.sqrt(2), 0, -b / 2],
                     [0, a / np.sqrt(2), b / 2], [0, a / np.sqrt(2), -b / 2]], dtype=complex)


def proj_E(s, s3):
    """E at s1=s2 (projective): {(sqrt(s/2),0,+-sqrt(s3/2)), (0,sqrt s,0)}."""
    a, b = np.sqrt(s), np.sqrt(s3)
    return np.array([[a / np.sqrt(2), 0, b / np.sqrt(2)], [a / np.sqrt(2), 0, -b / np.sqrt(2)],
                     [0, a, 0]], dtype=complex)


def proj_Ep(s, s3):
    a, b = np.sqrt(s), np.sqrt(s3)
    return np.array([[a, 0, 0], [0, a / np.sqrt(2), b / np.sqrt(2)], [0, a / np.sqrt(2), -b / np.sqrt(2)]],
                    dtype=complex)


def rotate(V, alpha):
    return (embed(su2_z_to(alpha)) @ V.T).T


def check_resolves(V, s, s3, tol=1e-12):
    M = V.T @ V.conj()          # sum_i v_i v_i^dag  (rows v_i)
    return np.max(np.abs(M - np.diag([s, s, s3]))) < tol


def rays_top(n):
    """common rays e(n) = (c(n), 0) for unit vectors n (N x 3) -> (N x 3) complex."""
    th = np.arccos(np.clip(n[:, 2], -1, 1))
    ph = np.arctan2(n[:, 1], n[:, 0])
    E = np.zeros((len(n), 3), dtype=complex)
    E[:, 0] = np.cos(th / 2)
    E[:, 1] = np.exp(1j * ph) * np.sin(th / 2)
    return E


def rays_cp2(chi, psi, phi, eta):
    """general common ray e = (cos chi c(n), e^{i eta} sin chi), n = n(psi, phi)."""
    chi, psi, phi, eta = map(np.atleast_1d, (chi, psi, phi, eta))
    E = np.zeros((len(chi), 3), dtype=complex)
    E[:, 0] = np.cos(chi) * np.cos(psi / 2)
    E[:, 1] = np.cos(chi) * np.exp(1j * phi) * np.sin(psi / 2)
    E[:, 2] = np.exp(1j * eta) * np.sin(chi)
    return E


def ratios(V, E):
    """r_i(e) = |e^dag v_i|^2 / |v_i|^2 ; returns (N x n_out)."""
    num = np.abs(E.conj() @ V.T) ** 2
    return num / np.sum(np.abs(V) ** 2, axis=1)[None, :]


def eDe(E, s, s3):
    return s * (np.abs(E[:, 0]) ** 2 + np.abs(E[:, 1]) ** 2) + s3 * np.abs(E[:, 2]) ** 2


def unit_sphere(N, rng, hemi=False):
    X = rng.normal(size=(N, 3))
    X /= np.linalg.norm(X, axis=1)[:, None]
    if hemi:
        X[:, 2] = np.abs(X[:, 2])
    return X
