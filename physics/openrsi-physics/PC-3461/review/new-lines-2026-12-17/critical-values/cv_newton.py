"""Newton refinement of critical points of a phase at fixed K.  FLOATING POINT.

Newton on grad Theta = 0 in the scaled frame X, with a 9-point finite-difference stencil of step
h = HREL * depth, depth = distance (scaled, along the ray from c(K)) to the stable curve, recomputed at every
iteration.  Steps are clipped to 0.3 * depth (never jump across the curve).  The normalized gradient
    gn = |grad Theta| * depth / (omega/(pi gamma))
is O(1) on generic points near the curve (the deep-end slope), so gn < 1e-7 is a converged critical point.
The run stops as 'escaped' if the depth falls below 1e-11 of R (precision floor), as 'nan' if a stencil
point is not a complete return shot, and as 'centre' if it converges onto c(K) itself (0/0 point).

Usage (library): newton(phase, K, X0) -> dict
"""
import math

import numpy as np

import cv_phase as P


def stencil(phase, K, lev, X, h):
    f = {}
    for i in (-1, 0, 1):
        for j in (-1, 0, 1):
            f[i, j] = P.value(phase, K, lev.A(X + h*np.array([i, j], dtype=float)))
    g = np.array([(f[1, 0] - f[-1, 0])/(2*h), (f[0, 1] - f[0, -1])/(2*h)])
    H = np.array([[(f[1, 0] + f[-1, 0] - 2*f[0, 0])/h**2, (f[1, 1] - f[1, -1] - f[-1, 1] + f[-1, -1])/(4*h**2)],
                  [0.0, (f[0, 1] + f[0, -1] - 2*f[0, 0])/h**2]])
    H[1, 0] = H[0, 1]
    return f[0, 0], g, H


def newton(phase, K, X0, maxit=40, HREL=2e-3, tol=1e-7):
    lev = P.Level(K)
    X = np.array(X0, dtype=float)
    scale = lev.fr.om/(math.pi*lev.fr.gam)
    Rg = None
    hist = []
    status = 'maxit'
    for it in range(maxit):
        ang, r = lev.polar(X)
        Rr = lev.R(ang, r_pt=r, r_guess=Rg)
        if not np.isfinite(Rr):
            status = 'noR'
            break
        Rg = Rr
        depth = Rr - r
        if depth < 1e-11*Rr:
            status = 'escaped'
            break
        h = HREL*min(depth, max(r, 1e-6*Rr))
        T, g, H = stencil(phase, K, lev, X, h)
        if not (np.all(np.isfinite(g)) and np.all(np.isfinite(H))):
            status = 'nan'
            break
        gn = float(np.linalg.norm(g)*depth/scale)
        hist.append((X.copy(), T, gn, depth/Rr))
        if gn < tol:
            status = 'converged'
            break
        try:
            dX = -np.linalg.solve(H, g)
        except np.linalg.LinAlgError:
            status = 'singular'
            break
        nd = np.linalg.norm(dX)
        lim = 0.3*depth
        if nd > lim:
            dX *= lim/nd
        if r < 1e-9*Rr and it > 3:
            status = 'centre'
            break
        X = X + dX
    ang, r = lev.polar(X)
    res = dict(phase=phase, K=K, status=status, X=X, ang=ang, r=r, it=len(hist))
    if hist:
        res.update(T=hist[-1][1], gn=hist[-1][2], rel_depth=hist[-1][3], R=Rg)
    if status == 'converged':
        ev = np.linalg.eigvalsh(H)
        res['H'] = H
        res['ev'] = ev
        res['type'] = 'min' if ev[0] > 0 else ('max' if ev[1] < 0 else 'saddle')
        # Hessian normalized by the deep-end scale: ev * depth^2 / scale
        res['ev_n'] = ev*depth**2/scale
        res['depth'] = depth
    res['hist_T'] = [h[1] for h in hist]
    res['hist_gn'] = [h[2] for h in hist]
    res['hist_depth'] = [h[3] for h in hist]
    return res
