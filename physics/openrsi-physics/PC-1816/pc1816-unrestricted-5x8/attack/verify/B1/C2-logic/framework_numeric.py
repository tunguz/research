#!/usr/bin/env python3
"""Numerical sanity check of the coordinate framework used by the algebraic certificates:
for random Hermitian PD K and a random K-orthonormal reference basis E (columns),
  (1) E^* K^m E = N^(m-1) with N = E^-1 K E Hermitian PD  (m = -3..4);
  (2) mode B: M_n = X^n (n>=0), adj(X)^-n (n<0) with X = N is a positive multiple of N^n;
      mode A: X = N^-1 and n -> -n gives the same;
  (3) conj(x cross y) is Hermitian-orthogonal to x and y;
  (4) a realization-like configuration: random vectors v, w with v^* K^m w = 0 imposed by
      projection; check v_vec^* N^(m-1) w_vec = 0 in reference coordinates."""
import numpy as np
rng = np.random.default_rng(1)
def rH(n=3):
    A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return A @ A.conj().T + 0.1 * np.eye(3)
def mpow(A, n):
    w, V = np.linalg.eigh(A)
    return (V * w ** n) @ V.conj().T
def adj(A):
    return np.linalg.det(A) * np.linalg.inv(A)
worst = 0.0
for trial in range(200):
    K = rH()
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    E = mpow(K, -0.5) @ Q                      # K-orthonormal columns
    assert np.allclose(E.conj().T @ K @ E, np.eye(3))
    N = np.linalg.inv(E) @ K @ E
    assert np.allclose(N, N.conj().T) and np.all(np.linalg.eigvalsh((N + N.conj().T) / 2) > 0)
    for m in range(-3, 5):
        lhs = E.conj().T @ mpow(K, m) @ E
        rhs = mpow((N + N.conj().T) / 2, m - 1)
        worst = max(worst, np.abs(lhs - rhs).max() / max(1, np.abs(lhs).max()))
    for mode in 'AB':
        Xm = N if mode == 'B' else np.linalg.inv(N)
        Xm = (Xm + Xm.conj().T) / 2
        d = np.real(np.linalg.det(Xm))
        assert d > 0
        for n in range(-3, 4):
            nn = n if mode == 'B' else -n
            M = np.linalg.matrix_power(Xm, nn) if nn >= 0 else np.linalg.matrix_power(adj(Xm), -nn)
            ratio = M @ np.linalg.inv(mpow((N + N.conj().T) / 2, n))
            c = ratio[0, 0]
            assert abs(c.imag) < 1e-6 * abs(c) and c.real > 0 and np.allclose(ratio, c * np.eye(3), rtol=1e-6, atol=1e-6 * abs(c))
    x = rng.normal(size=3) + 1j * rng.normal(size=3)
    y = rng.normal(size=3) + 1j * rng.normal(size=3)
    u = np.conj(np.cross(x, y))
    assert abs(np.vdot(u, x)) < 1e-9 and abs(np.vdot(u, y)) < 1e-9
    m = int(rng.integers(-2, 3))
    v = rng.normal(size=3) + 1j * rng.normal(size=3)
    w = rng.normal(size=3) + 1j * rng.normal(size=3)
    Km = mpow(K, m)
    v = v - (np.vdot(Km @ w, v) / np.vdot(Km @ w, Km @ w)) * (Km @ w)   # now v^* K^m w = 0
    assert abs(np.vdot(v, Km @ w)) < 1e-9
    vv, ww = np.linalg.solve(E, v), np.linalg.solve(E, w)
    assert abs(np.vdot(vv, mpow((N + N.conj().T) / 2, m - 1) @ ww)) < 1e-8 * np.linalg.norm(vv) * np.linalg.norm(ww) * 1e3
print('framework numeric checks passed; worst rel. error in (1):', worst)
