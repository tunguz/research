#!/usr/bin/env python3
"""Numerical sanity test of the coordinate semantics used by the algebraic certificates.

Random PD K and a random K-orthonormal reference basis E (columns).  Coordinates v_vec = E^-1 v.
Claims tested:
  (1) N = E^-1 K E is Hermitian PD;
  (2) a^* K^m b == a_vec^* N^(m-1) b_vec for m in -4..5;
  (3) mode B (X = N): M_n = X^n (n>=0), adj(X)^|n| (n<0) is a positive multiple of N^n;
      mode A (X = N^-1): M_n = the same with n -> -n is a positive multiple of N^n;
  (4) CROSS: for v_vec orthogonal (Hermitian) to y1, y2, conj(y1 x y2) is a multiple of v_vec;
  (5) phase normalisation: E' = E D^* gives N' = D N D^*, v'_vec = D v_vec.
"""
import numpy as np

rng = np.random.default_rng(1)


def rand_pd():
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    return A @ A.conj().T + 0.3 * np.eye(3)


def mpow(M, n):
    w, U = np.linalg.eigh(M)
    return (U * w ** n) @ U.conj().T


def adj(M):
    return np.linalg.det(M) * np.linalg.inv(M)


worst = 0.0
for trial in range(200):
    K = rand_pd()
    # random K-orthonormal basis: E = K^-1/2 U
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    E = mpow(K, -0.5) @ Q
    assert np.allclose(E.conj().T @ K @ E, np.eye(3))
    Ei = np.linalg.inv(E)
    N = Ei @ K @ E
    assert np.allclose(N, N.conj().T) and np.all(np.linalg.eigvalsh((N + N.conj().T) / 2) > 0)
    a = rng.normal(size=3) + 1j * rng.normal(size=3)
    b = rng.normal(size=3) + 1j * rng.normal(size=3)
    av, bv = Ei @ a, Ei @ b
    for m in range(-4, 6):
        lhs = a.conj() @ mpow(K, m) @ b
        rhs = av.conj() @ mpow(N, m - 1) @ bv
        worst = max(worst, abs(lhs - rhs) / (1 + abs(lhs)))
    for mode in 'AB':
        Xm = N if mode == 'B' else np.linalg.inv(N)
        for n in range(-4, 5):
            nn = -n if mode == 'A' else n
            M = np.eye(3) if nn == 0 else (np.linalg.matrix_power(Xm, nn) if nn > 0 else np.linalg.matrix_power(adj(Xm), -nn))
            T = mpow(N, n)
            ratio = M @ np.linalg.inv(T)
            c = ratio[0, 0].real
            assert c > 0 and np.allclose(ratio, c * np.eye(3), rtol=1e-7, atol=1e-7 * c), (mode, n)
    # CROSS
    v = rng.normal(size=3) + 1j * rng.normal(size=3)
    B = np.linalg.svd(v.conj()[None, :])[2].conj().T[:, 1:]  # orthonormal basis of v-perp (Hermitian)
    y1 = B @ (rng.normal(size=2) + 1j * rng.normal(size=2))
    y2 = B @ (rng.normal(size=2) + 1j * rng.normal(size=2))
    assert abs(v.conj() @ y1) < 1e-10 and abs(v.conj() @ y2) < 1e-10
    z = np.conj(np.cross(y1, y2))
    lam = (v.conj() @ z) / (v.conj() @ v)
    assert np.allclose(z, lam * v)
    # phase normalisation
    D = np.diag(np.exp(1j * rng.uniform(0, 2 * np.pi, 3)))
    E2 = E @ D.conj().T
    assert np.allclose(E2.conj().T @ K @ E2, np.eye(3))
    N2 = np.linalg.inv(E2) @ K @ E2
    assert np.allclose(N2, D @ N @ D.conj().T)
    assert np.allclose(np.linalg.inv(E2) @ a, D @ av)
print({'trials': 200, 'max_rel_err_formula_2': worst, 'all_asserts': 'passed'})
