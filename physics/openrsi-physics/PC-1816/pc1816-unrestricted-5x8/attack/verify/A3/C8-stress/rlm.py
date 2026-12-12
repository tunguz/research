#!/usr/bin/env python3
"""Independent fixed-state realizer for steered-basis G-adjacency cores (C8 stress test).

Written from scratch (does not import region_real / real3).  Unknowns: one unitary U_x per
Alice setting (phi_{x,i} = column i of U_x), kept EXACTLY unitary: Riemannian
Levenberg-Marquardt with updates U_x <- U_x exp(i H_x), H_x Hermitian with zero diagonal
(the diagonal only rephases columns, which cannot change |phi_u^* G phi_v|).
Residuals: r_e = phi_u^* G phi_v for every edge e = (u, v) (real and imaginary parts),
G = diag(g) fixed.  Cost = sum_e |r_e|^2.  Many starts are run as one numpy batch.
"""
import numpy as np

PAIRS = [(0, 1), (0, 2), (1, 2)]


def setup(P, edges):
    E = [((int(u[0]), int(u[1])), (int(v[0]), int(v[1]))) for u, v in edges]
    iu = np.array([3 * u[0] + u[1] for u, v in E])
    iv = np.array([3 * v[0] + v[1] for u, v in E])
    return E, iu, iv


def random_unitaries(rng, B, P):
    Z = rng.normal(size=(B, P, 3, 3)) + 1j * rng.normal(size=(B, P, 3, 3))
    Q, R = np.linalg.qr(Z)
    d = np.diagonal(R, axis1=-2, axis2=-1)
    return Q * (d / np.abs(d))[..., None, :]


def residual(U, g, iu, iv):
    B, P = U.shape[:2]
    Phi = np.swapaxes(U, -1, -2).reshape(B, 3 * P, 3)          # rows = phi vectors
    M = np.einsum('bpk,k,bqk->bpq', Phi.conj(), g, Phi)        # M[p,q] = phi_p^* G phi_q
    r = M[:, iu, iv]
    return r, M


def jacobian(M, P, E):
    """d r_e / d theta, theta = 6 params per setting (3 pairs x {real rot, complex rot}).

    Moves (tangent at theta = 0):  pair (k,l):
      'A' (real rotation):  d phi_k = -phi_l,  d phi_l = +phi_k
      'S' (complex):        d phi_k = i phi_l, d phi_l = i phi_k
    dr_e = (d phi_u)^* G phi_v + phi_u^* G (d phi_v).
    """
    B = M.shape[0]
    J = np.zeros((B, len(E), 6 * P), complex)
    for e, ((x, i), (y, j)) in enumerate(E):
        u, v = 3 * x + i, 3 * y + j
        for p, (k, l) in enumerate(PAIRS):
            # setting x moves phi_u (if i in {k,l})
            if i == k:
                J[:, e, 6 * x + 2 * p] += np.conj(-1) * M[:, 3 * x + l, v]
                J[:, e, 6 * x + 2 * p + 1] += np.conj(1j) * M[:, 3 * x + l, v]
            elif i == l:
                J[:, e, 6 * x + 2 * p] += np.conj(1) * M[:, 3 * x + k, v]
                J[:, e, 6 * x + 2 * p + 1] += np.conj(1j) * M[:, 3 * x + k, v]
            # setting y moves phi_v (if j in {k,l})
            if j == k:
                J[:, e, 6 * y + 2 * p] += -1 * M[:, u, 3 * y + l]
                J[:, e, 6 * y + 2 * p + 1] += 1j * M[:, u, 3 * y + l]
            elif j == l:
                J[:, e, 6 * y + 2 * p] += 1 * M[:, u, 3 * y + k]
                J[:, e, 6 * y + 2 * p + 1] += 1j * M[:, u, 3 * y + k]
    return J


def herm_from_theta(th):
    """th: (..., 6) -> Hermitian (..., 3, 3) with zero diagonal such that i*H generates the moves."""
    sh = th.shape[:-1]
    H = np.zeros(sh + (3, 3), complex)
    for p, (k, l) in enumerate(PAIRS):
        a, s = th[..., 2 * p], th[..., 2 * p + 1]
        # real rotation: i*H has [k,l] = -a? we need d phi_l = a phi_k, d phi_k = -a phi_l
        # d U = U (iH) ; column l gets sum_m phi_m (iH)[m,l]; want (iH)[k,l] = a, (iH)[l,k] = -a
        # complex: want (iH)[l,k] = i s (d phi_k gets i s phi_l), (iH)[k,l] = i s
        H[..., k, l] += -1j * a + s
        H[..., l, k] += 1j * a + s
    return H


def expi(H):
    w, V = np.linalg.eigh(H)
    return np.einsum('...ij,...j,...kj->...ik', V, np.exp(1j * w), V.conj())


def solve_batch(P, edges, g, B=64, iters=3000, seed=0, U0=None, tol=1e-34, mu0=1e-3):
    E, iu, iv = setup(P, edges)
    g = np.asarray(g, float)
    rng = np.random.default_rng(seed)
    U = random_unitaries(rng, B, P) if U0 is None else np.array(U0)
    r, M = residual(U, g, iu, iv)
    cost = np.sum(np.abs(r) ** 2, axis=1)
    mu = np.full(B, mu0)
    n = 6 * P
    eye = np.eye(n)
    for it in range(iters):
        act = cost > tol
        if not act.any():
            break
        J = jacobian(M, P, E)
        Jr = np.concatenate([J.real, J.imag], axis=1)            # (B, 2E, n)
        rr = np.concatenate([r.real, r.imag], axis=1)            # (B, 2E)
        A = np.einsum('bei,bej->bij', Jr, Jr)
        gr = np.einsum('bei,be->bi', Jr, rr)
        step = -np.linalg.solve(A + mu[:, None, None] * eye, gr[..., None])[..., 0]
        step[~act] = 0.0
        H = herm_from_theta(step.reshape(B, P, 6))
        Un = U @ expi(H)
        rn, Mn = residual(Un, g, iu, iv)
        cn = np.sum(np.abs(rn) ** 2, axis=1)
        acc = (cn < cost) & act
        U[acc], r[acc], M[acc], cost[acc] = Un[acc], rn[acc], Mn[acc], cn[acc]
        mu[acc] = np.maximum(mu[acc] / 3.0, 1e-15)
        mu[~acc & act] = np.minimum(mu[~acc & act] * 4.0, 1e12)
    return cost, U


def check_jacobian(P, edges, g, seed=1, h=1e-6):
    """Finite-difference check of the analytic Jacobian (sanity)."""
    E, iu, iv = setup(P, edges)
    rng = np.random.default_rng(seed)
    U = random_unitaries(rng, 1, P)
    r, M = residual(U, np.asarray(g, float), iu, iv)
    J = jacobian(M, P, E)[0]
    err = 0.0
    for q in range(6 * P):
        th = np.zeros(6 * P)
        th[q] = h
        Un = U @ expi(herm_from_theta(th.reshape(1, P, 6)))
        rn, _ = residual(Un, np.asarray(g, float), iu, iv)
        fd = (rn[0] - r[0]) / h
        err = max(err, float(np.max(np.abs(fd - J[:, q]))))
    return err
