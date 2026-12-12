#!/usr/bin/env python3
"""Independent free-state realizer (C8 stress): Riemannian LM over Alice unitaries (exactly
unitary, as in rlm.py) PLUS the state, restricted to a sub-region of the admissible region
that stays a fixed distance away from the excluded triangle edge.

State chart (A2's bilinear quadrilateral, m = 13, s1 = 1):
    (s2, s3) = Q(u, v),  u = sin^2 a in [0, 1],  v = v0 + (1 - v0) sin^2 b in [v0, 1]
v = 0 is the triangle edge s2 + s3 = 1; v >= v0 keeps the triangle slack >= ~ v0 * (min slack
at v = 1 for the given u) > 0, so ANY zero found here is a realization strictly inside.
Optionally (line mode) s3 fixed and s2 = 1 - s3 + d0 + t^2 (slack >= d0).
"""
import numpy as np
from rlm import setup, random_unitaries, residual, jacobian, herm_from_theta, expi

M = 13
H = 1.0 / (2 * M)
P00, P10, P11, P01 = map(np.array, ([0.5, 0.5], [1 - H, H], [1.0, H], [1.0, 1.0]))


def chart(ab, v0):
    a, b = ab[..., 0], ab[..., 1]
    u = np.sin(a) ** 2
    du = np.sin(2 * a)
    v = v0 + (1 - v0) * np.sin(b) ** 2
    dv = (1 - v0) * np.sin(2 * b)
    s = ((1 - u) * (1 - v))[..., None] * P00 + (u * (1 - v))[..., None] * P10 + (u * v)[..., None] * P11 \
        + ((1 - u) * v)[..., None] * P01
    s_u = (1 - v)[..., None] * (P10 - P00) + v[..., None] * (P11 - P01)
    s_v = (1 - u)[..., None] * (P01 - P00) + u[..., None] * (P11 - P10)
    ds_da = s_u * du[..., None]
    ds_db = s_v * dv[..., None]
    return s, ds_da, ds_db


def line_chart(t, s3, d0):
    # s2 in [1 - s3 + d0, 1]: ordered (s1 = 1 stays the largest amplitude), slack >= d0
    w = s3 - d0
    s2 = 1 - s3 + d0 + w * np.sin(t[..., 0]) ** 2
    s = np.stack([s2, np.full_like(s2, s3)], axis=-1)
    ds = np.stack([w * np.sin(2 * t[..., 0]), np.zeros_like(s2)], axis=-1)
    return s, ds


def solve_free(P, edges, B=64, iters=3000, seed=0, v0=1e-3, tol=1e-34, mu0=1e-3, line=None):
    """line=None: free (u, v) with v >= v0.  line=(s3, d0): s3 fixed, slack >= d0, 1 state param."""
    E, iu, iv = setup(P, edges)
    rng = np.random.default_rng(seed)
    U = random_unitaries(rng, B, P)
    ns = 2 if line is None else 1
    if line is None:
        X = np.stack([rng.uniform(0, np.pi, B), rng.uniform(0, np.pi, B)], axis=-1)
    else:
        X = rng.uniform(0, np.pi, (B, 1))

    def state(X):
        if line is None:
            s, da, db = chart(X, v0)
            dsx = np.stack([da, db], axis=1)            # (B, 2 params, 2 coords)
        else:
            s, ds = line_chart(X, *line)
            dsx = ds[:, None, :]
        g = np.stack([np.ones(len(X)), s[:, 0] ** 2, s[:, 1] ** 2], axis=-1)
        dg = np.zeros((len(X), ns, 3))
        dg[:, :, 1] = 2 * s[:, None, 0] * dsx[:, :, 0]
        dg[:, :, 2] = 2 * s[:, None, 1] * dsx[:, :, 1]
        return s, g, dg

    def res_all(U, X):
        s, g, dg = state(X)
        Bn = U.shape[0]
        Phi = np.swapaxes(U, -1, -2).reshape(Bn, 3 * P, 3)
        Mm = np.einsum('bpk,bk,bqk->bpq', Phi.conj(), g, Phi)
        r = Mm[:, iu, iv]
        # d r_e / d state param = sum_k conj(phi_u[k]) phi_v[k] dg_k
        pr = Phi[:, iu, :].conj() * Phi[:, iv, :]       # (B, E, 3)
        Js = np.einsum('bek,bpk->bep', pr, dg)
        return r, Mm, Js, s

    r, Mm, Js, s = res_all(U, X)
    cost = np.sum(np.abs(r) ** 2, axis=1)
    mu = np.full(B, mu0)
    n = 6 * P + ns
    eye = np.eye(n)
    for it in range(iters):
        act = cost > tol
        if not act.any():
            break
        J = np.concatenate([jacobian(Mm, P, E), Js], axis=2)
        Jr = np.concatenate([J.real, J.imag], axis=1)
        rr = np.concatenate([r.real, r.imag], axis=1)
        A = np.einsum('bei,bej->bij', Jr, Jr)
        gr = np.einsum('bei,be->bi', Jr, rr)
        step = -np.linalg.solve(A + mu[:, None, None] * eye, gr[..., None])[..., 0]
        step[~act] = 0.0
        Un = U @ expi(herm_from_theta(step[:, :6 * P].reshape(B, P, 6)))
        Xn = X + step[:, 6 * P:]
        rn, Mn, Jsn, sn = res_all(Un, Xn)
        cn = np.sum(np.abs(rn) ** 2, axis=1)
        acc = (cn < cost) & act
        U[acc], X[acc], r[acc], Mm[acc], Js[acc], s[acc], cost[acc] = \
            Un[acc], Xn[acc], rn[acc], Mn[acc], Jsn[acc], sn[acc], cn[acc]
        mu[acc] = np.maximum(mu[acc] / 3.0, 1e-15)
        mu[~acc & act] = np.minimum(mu[~acc & act] * 4.0, 1e12)
    return cost, U, X, s
