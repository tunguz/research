"""Nonlinear circular stationary Einstein residual. See gram.md.

Use the AdS radius as length unit. Inputs are values and actual partial
derivatives in arbitrary base coordinates. Arbitrary leading batch dimensions
are allowed. No discretization or particular coordinates on the Killing
algebra are assumed.
"""
import numpy as np


def einstein(G, dG, d2G, h, dh, d2h):
    """Return the two nontrivial blocks of Ricci+4g, in input coordinates.

    G[...,a,b] is the Lorentzian three-Killing Gram matrix and h[...,i,j]
    the Riemannian two-dimensional base metric. Derivative indices precede
    metric indices, e.g. dG[...,i,a,b] and d2h[...,i,j,k,l]. Use only
    away from rods and radial endpoints.
    """
    G, dG, d2G, h, dh, d2h = map(np.asarray, (G, dG, d2G, h, dh, d2h))
    if (G.shape[-2:] != (3, 3) or dG.shape[-3:] != (2, 3, 3)
            or d2G.shape[-4:] != (2, 2, 3, 3) or h.shape[-2:] != (2, 2)
            or dh.shape[-3:] != (2, 2, 2) or d2h.shape[-4:] != (2, 2, 2, 2)):
        raise ValueError("Check the base and Gram indices.")
    hi = np.linalg.inv(h)
    lo = .5*(dh.swapaxes(-3, -2) + dh.swapaxes(-3, -1) - dh)
    ga = np.einsum('...ij,...jkl->...ikl', hi, lo)
    # The only independent curvature component on the two-dimensional base.
    R = (d2h[..., 0, 1, 0, 1] - .5*(d2h[..., 0, 0, 1, 1]+d2h[..., 1, 1, 0, 0])
         + (lo[..., :, 0, 1]*ga[..., :, 0, 1]
            -lo[..., :, 0, 0]*ga[..., :, 1, 1]).sum(axis=-1))
    curvature = R/np.linalg.det(h)
    inv = np.linalg.inv(G)
    A = inv[..., None, :, :] @ dG
    ds = .5*np.trace(A, axis1=-2, axis2=-1)
    aa = np.einsum('...iab,...jba->...ij', A, A)
    cov = d2G - np.einsum('...kij,...kab->...ijab', ga, dG)
    Hess = .5*(np.einsum('...ab,...ijba->...ij', inv, cov) - aa)
    base = (curvature+4)[..., None, None]*h - Hess - .25*aa
    current = (cov + np.einsum('...i,...jab->...ijab', ds, dG)
               - np.einsum('...iab,...jbc->...ijac', dG, A))
    fiber = 4*G - .5*np.einsum('...ij,...ijab->...ab', hi, current)
    return fiber, base


def normalized(G, h, fiber, base):
    """Orthonormal components with the time vector normal to the axial orbits.

    The angular 2x2 block and the base block must be positive definite.
    The component max in this frame is a diagnostic, not an invariant norm.
    """
    G = np.asarray(G)
    m = G[..., 1:, 1:]
    a = G[..., 1:, :1]
    shift = np.linalg.solve(m, a)
    lapse2 = (a*shift).sum(axis=(-2, -1)) - G[..., 0, 0]
    if np.any(lapse2 <= 0):
        raise ValueError("The Killing plane must have Lorentzian signature.")
    frame = np.zeros_like(G, dtype=np.result_type(G, 1.))
    frame[..., 0, 0] = 1/np.sqrt(lapse2)
    frame[..., 1:, :1] = -shift/np.sqrt(lapse2)[..., None, None]
    frame[..., 1:, 1:] = np.linalg.inv(np.linalg.cholesky(m)).swapaxes(-1, -2)
    spatial = np.linalg.inv(np.linalg.cholesky(h))
    return (frame.swapaxes(-1, -2) @ fiber @ frame,
            spatial @ base @ spatial.swapaxes(-1, -2))


def spin_density(G, dG, h):
    """Dimensionless Komar integrands for psi,phi, in the unit-radius metric.

    Base indices are outward radial coordinate, angular coordinate. The
    first Killing generator is time, with any constant rotation of the frame.
    Use the unscaled metric. The angular period lattice is fixed in gram.md.
    """
    G, dG, h = map(np.asarray, (G, dG, h))
    hi = np.linalg.inv(h)
    weight = np.sqrt(-np.linalg.det(G)*np.linalg.det(h))
    current = np.einsum('...a,...iaj->...ij', np.linalg.inv(G)[..., 0, :], dG[..., 1:])
    return -weight[..., None]*np.einsum('...i,...ij->...j', hi[..., 0, :], current)
