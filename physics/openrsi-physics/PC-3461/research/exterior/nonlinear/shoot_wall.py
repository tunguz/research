"""Expose the compact Gaussian null series in the common unit-radius angular chart."""

from functools import lru_cache

import numpy as np
from axes import horizon as angular_data
from shoot import Recurrence, horizon, basis, synthesize, metric, shifted


@lru_cache(maxsize=4)
def coefficients(tau, n, N, scale):
    return Recurrence(tau, n, scale=scale).extend(N).coeff


def wall(tau, mu, rho, n=48, N=12, scale=1.2):
    """Return g, dg, ddg in coordinates (v, rho, mu, psi, phi), AdS radius 1.

    mu is 1D with |mu|<1. rho > 0 is scalar or broadcast to mu. Trace is normalized to one.
    Returned derivatives are partial derivatives, even when rho is an array.
    Shapes are (nmu,5,5), (nmu,2,5,5), (nmu,2,2,5,5).
    The derivative directions are rho and mu, in that order.
    """
    x = np.atleast_1d(np.asarray(mu, dtype=float))
    rho = np.broadcast_to(np.asarray(rho, dtype=float), x.shape)
    if x.ndim != 1 or np.any(abs(x) >= 1) or np.any(rho <= 0) or scale <= 0:
        raise ValueError("Require interior orbit points and positive radius and scale.")
    fr, bg = horizon(tau, x)
    coeff = coefficients(tau, n, N, scale)
    modes = basis(x, n)
    z = rho / (scale + rho)
    Y = None
    for j in range(N + 1):
        q = bg if j == 0 else synthesize(coeff[j - 1], modes)
        raw = metric(fr, q, j)
        if Y is None:
            Y = [np.zeros_like(v) for v in raw]
        for k in range(3):
            r = raw if k == 0 else shifted(raw, j, k)
            for a, b in zip(Y, r):
                a += z[:, None, None] ** (j + k) * b
    # Map coordinate differentials to the frame frozen at each test point.
    # Powers of (1-z) strip the radial conformal frame used in the recurrence.
    u = fr[0]
    h = angular_data(tau, x)
    L, D, p = h["ell"], h["D"], np.sqrt(h["P"])
    A = np.zeros_like(Y[0])
    A[:, 0, 0] = 4 * rho
    A[:, 1, 1] = 1 / rho
    A[:, 2, 2] = 1 / u
    A[:, 3, 4] = L * u / p
    A[:, 4, 3] = L * D * p
    A[:, 4, 4] = L * D * p * h["C"]
    A[:, 2:] /= 1 - z[:, None, None]
    factors = np.stack([np.ones_like(x) / rho, 1 / (u * (1 - z))])

    def coord(X):
        return A.swapaxes(-2, -1) @ X @ A / 4

    g = coord(Y[0])
    dg = coord(Y[1]) * factors[..., None, None]
    ddg = coord(Y[2]) * (factors[None] * factors[:, None])[..., None, None]
    return g, dg.swapaxes(0, 1), np.moveaxis(ddg, 2, 0)


def quotient(g, dg, ddg):
    """Return Gram and orthogonal base jets, with orbit order (v, psi, phi).

    Both returned triples have the same axis conventions as wall.
    """
    k = [0, 3, 4]
    b = [1, 2]
    G, dG, ddG = (v[..., k, :][..., :, k] for v in (g, dg, ddg))
    I = np.linalg.inv(G)
    T = np.zeros((len(g), 5, 2))
    T[:, b] = np.eye(2)
    T[:, k] = -I @ g[:, k, :][:, :, b]
    dT = np.zeros((len(g), 2, 5, 2))
    dT[:, :, k] = -I[:, None] @ (dg @ T[:, None])[:, :, k]
    t = T.swapaxes(-2, -1)
    H = t @ g @ T
    dH = t[:, None] @ dg @ T[:, None]
    A = dT[:, None].swapaxes(-2, -1) @ dg[:, :, None] @ T[:, None, None]
    ddH = t[:, None, None] @ ddg @ T[:, None, None] + A + A.swapaxes(-2, -1)
    return (G, dG, ddG), (H, dH, ddH)
