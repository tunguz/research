#!/usr/bin/env python3
"""Numerical sanity test of the coordinate semantics used in indep_check.py.

Random PD K and random K-orthonormal bases (reference setting R and another setting).  With S the
reference basis, N = S^-1 K S; check a^* K^m b == a_vec^* N^(m-1) b_vec, and that indep_check.apply(n, ., mode)
evaluated at X = N (mode B) or X = N^-1 (mode A) is a POSITIVE multiple of N^n v.  Also check all
STRICT atoms are > 0 at random PD X.
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as ic  # noqa: E402

rng = np.random.default_rng(1)


def ev_r(p, x):
    s = 0.0
    for e, c in p.items():
        t = float(c)
        for k, ek in enumerate(e):
            if ek:
                t *= x[k] ** ek
        s += t
    return s


def ev_c(p, x):
    return ev_r(p[0], x) + 1j * ev_r(p[1], x)


def xvars(X):
    return [X[0, 0].real, X[1, 1].real, X[2, 2].real, X[0, 1].real, X[0, 1].imag,
            X[0, 2].real, X[0, 2].imag, X[1, 2].real, X[1, 2].imag]


def rand_pd():
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    return A @ A.conj().T + 0.3 * np.eye(3)


def k_orthonormal(K):
    # columns s_i with s_i^* K s_j = delta_ij : s = K^{-1/2} U
    w, Q = np.linalg.eigh(K)
    Kmh = Q @ np.diag(w ** -0.5) @ Q.conj().T
    U, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    return Kmh @ U


worst = 0.0
for trial in range(20):
    K = rand_pd()
    S = k_orthonormal(K)
    T = k_orthonormal(K)
    N = np.linalg.solve(S, K @ S)
    assert np.allclose(N, N.conj().T, atol=1e-9) and np.all(np.linalg.eigvalsh((N + N.conj().T) / 2) > 0)
    a, b = S[:, 1], T[:, 2]
    av, bv = np.linalg.solve(S, a), np.linalg.solve(S, b)
    for m in range(-3, 4):
        lhs = a.conj() @ np.linalg.matrix_power(K, m) @ b if m >= 0 else a.conj() @ np.linalg.matrix_power(np.linalg.inv(K), -m) @ b
        Nm = np.linalg.matrix_power(N, m - 1) if m - 1 >= 0 else np.linalg.matrix_power(np.linalg.inv(N), 1 - m)
        rhs = av.conj() @ Nm @ bv
        worst = max(worst, abs(lhs - rhs) / (1 + abs(lhs)))
    for mode in ('A', 'B'):
        X = N if mode == 'B' else np.linalg.inv(N)
        xv = xvars(X)
        v = [ic.c_real(ic.r_const(1)), ic.CZ, ic.CZ]
        for n in range(-3, 4):
            got = np.array([ev_c(c, xv) for c in ic.apply(n, v, mode)])
            want = (np.linalg.matrix_power(N, n) if n >= 0 else np.linalg.matrix_power(np.linalg.inv(N), -n)) @ np.array([1, 0, 0])
            ratio = got @ want.conj() / (want @ want.conj())
            assert abs(ratio.imag) < 1e-8 * abs(ratio) and ratio.real > 0, (mode, n, ratio)
            assert np.allclose(got, ratio * want, rtol=1e-8, atol=1e-8)
    X = rand_pd()
    xv = xvars(X)
    for nm, p in ic.STRICT.items():
        val = ev_c(p, xv)
        assert abs(val.imag) < 1e-9 and val.real > 0, (nm, val)
print('semantics_test OK; worst relative mismatch of a^*K^m b vs coordinates:', worst)
