"""Horizon data for an extremal biaxial exterior in unit AdS radius.

See axes.md for the normalization. The saved Chebyshev profiles supply
floating-point approximations, independently of any choice of radial gauge.
"""
from functools import lru_cache
import json
from pathlib import Path

import numpy as np
from numpy.polynomial import Chebyshev

HERE = Path(__file__).resolve().parent
SPECTRUM = HERE.parents[1] / "spectrum"


@lru_cache(None)
def _source():
    files = ("profiles", "audit_profiles", "fourier_profiles")
    out = {}
    for name in files:
        for key, row in json.loads((SPECTRUM / (name+".json")).read_text()).items():
            if row["n"] != 1 or row["slope"] != 0:
                continue
            tau = row["tau"]
            if tau == -6 and key != "n1_-6_N64":
                continue
            if tau == 4 and key != "n1_4_N80":
                continue
            if tau not in out or out[tau][1]["N"] < row["N"]:
                out[tau] = key, row
    return out


@lru_cache(None)
def _background(tau):
    name, row = _source()[tau]
    G, B, P = (Chebyshev(row[key]) for key in ("G", "B", "P"))
    K = row["K"]
    antiderivative = G.integ(lbnd=0)
    U = 2 * antiderivative(1)
    ell = G(1)*np.sqrt(P(1))/B(1)
    D = 4*(1-U)/np.sqrt(K)
    # Compute 1/sqrt(B(cos(theta))) by cosine interpolation.  Its
    # constant term gives the strip width in conformal gauge.
    inv = Chebyshev.interpolate(lambda x: 1/np.sqrt(B(x)), 95)
    return G, B, P, K, antiderivative, ell, D, inv


def horizon(tau, x):
    """Return the section fields at normalized volume coordinate x.

    The near-horizon metric in static coordinates is
    Gamma (dr²/r²-r² dt²) + E dx²/(1-x²) + F(1-x²) dphi²
    + b(dpsi + C dphi + k r dt)².
    """
    x = np.asarray(x)
    G, B, P, K, int_G, ell, D, inv = _background(tau)
    g, p, b = G(x), P(x), B(x)
    q = (1-x*x)*b
    qp = (1-x*x)*B.deriv()(x) - 2*x*b
    # Integrate the angular 22 Einstein equation. Unlike integration
    # from a single rod, this makes the parity of omega explicit.
    omega = (2*int_G(x)-qp+q*(G.deriv()(x)/g+P.deriv()(x)/p))/np.sqrt(K)
    return dict(Gamma=g/4, E=g/(4*b), F=ell**2*b/(4*g*p),
                b=(ell*D)**2*p/4, C=omega/D, k=1/(ell*D),
                G=g, P=p, B=b, K=K, ell=ell, D=D, nu=1/inv.coef[0])


def isothermal(tau, z):
    """Return x from z=cos(theta), theta=nu*integral_x^1 1/sqrt(Q)."""
    z = np.asarray(z)
    inv = _background(tau)[-1]
    n = np.arange(1, len(inv.coef))
    coeff = inv.coef[1:] / n
    target = np.arccos(z)
    beta = target.copy()
    for _ in range(6):
        defect = (beta-target)*inv.coef[0] + np.sum(np.sin(beta[...,None]*n)*coeff,axis=-1)
        beta = beta - defect/inv(np.cos(beta))
    return np.cos(beta)


def _poly(z, *coeffs):
    val = coeffs[0]
    for a in coeffs[1:]:
        val = val*z + a
    return val


def _profiles(t, r, root):
    """Horner forms checked directly against lift.solution in axes_check."""
    a = 684*t*t - 133*t + 294
    p = _poly(t, 5401462500, 81439343750, 4186112756, -40708493833,
              59824062221, 14598423686, 321292216, 367064880, 67765824)
    h = _poly(t, 32408775000, 391409737500, -571488412500, 250958531250,
              134075943750, -225209512500, -12155062500)
    dq = 3*root*(p+r*h)/(560*a**3)
    p = _poly(t, 129318750, 365453125, -906637522, 291060833,
              203188398, -22646232, 14521248)
    h = _poly(t, 775912500, -135018750, -3426543750, 5390306250, -2604656250)
    db_over_b = -19*(p+r*h)/(1400*a**2)
    return dq, db_over_b


def linear(x):
    """Return (delta q_4, delta b_4) per unit alpha in unscaled Kerr time.

    Radius is held fixed by R=4*F*(1-z**2)/(1-U**2)=x, U=2*C. Input
    x=r^2>7/5 can be a scalar or array. The horizon limit uses the
    formal continuation of these first-order coefficients.
    """
    x = np.asarray(x, dtype=float)
    if np.any(~np.isfinite(x)) or np.any(x < 1.4):
        raise ValueError("Use finite x >= 7/5.")
    t = (x-1.4)/(x+3.8)
    # r = sum(t**n/(n*(n+1)),n>=3). Direct log formula at small t
    # would subtract quantities of order one.
    small = t < 0.1
    denominator = np.where(small, 1., x-1.4)
    r_large = 1 - 5.2/denominator*np.log((x+3.8)/5.2) - t/2 - t*t/6
    r_small = t**3*_poly(t, *(1/(j*(j+1)) for j in range(22,2,-1)))
    dq, rel = _profiles(t, np.where(small, r_small, r_large), np.sqrt(266.))
    return dq, rel*(x + (931/125)/x)


def boundary(z, b, C, E, F, q, w, N2):
    """Test a conformal end in the Hopf chart of axes.md.

    Input the leading angular coefficients on a distinct polynomial grid
    in [-1,1], with scalar broadcasting supported. Prefer Chebyshev or
    Legendre nodes. q = g(t,psi)/b, w is the dphi shift, and N2 is the
    squared lapse after removing both shifts. q4 is in the native time
    coordinate, q4_unit uses the mean lapse relative to the Hopf norm.
    """
    z = np.asarray(z, dtype=float)
    if (z.ndim != 1 or len(z) < 5 or np.max(np.abs(z)) > 1+1.e-13
            or len(np.unique(z)) != len(z)):
        raise ValueError("Use at least five distinct nodes in [-1,1].")
    values = np.column_stack([np.broadcast_to(v, z.shape)
                              for v in (b, 2*np.asarray(C), E, F, q, w, N2)])
    mat = np.polynomial.chebyshev.chebvander(z, len(z)-1)
    if not np.all(np.isfinite(values)) or np.linalg.cond(mat) > 1.e9:
        raise ValueError("Nonfinite data or an ill-conditioned angular grid.")
    polys = [Chebyshev(a) for a in np.linalg.solve(mat, values).T]
    # Gauss integrates the polynomial q(z) P4(U(z)) U'(z) exactly.
    g, weights = np.polynomial.legendre.leggauss(3*len(z))
    grid = np.r_[-1, g, 1]
    b, u, E, F, q, w, N2 = (p(grid) for p in polys)
    du = polys[1].deriv()(grid)
    if np.min([b, E, F, N2, du]) <= 0:
        raise ValueError("Need positive metric factors and a monotone Hopf coordinate.")
    rods = max(abs(u[0]+1), abs(u[-1]-1))
    h = np.r_[du[0], (1-u[1:-1]**2)/(1-g*g), du[-1]]
    if np.min(h) <= 0:
        raise ValueError("Hopf coordinate outside the open interval.")
    def mean(v):
        return np.dot(weights, (du*v)[1:-1])/(u[-1]-u[0])
    lapse = np.sqrt(N2/b)
    time = mean(lapse)
    p4 = (35*u**4-30*u**2+3)/8
    q4 = 4.5*np.dot(weights, (du*q*p4)[1:-1])
    def sup(v):
        return np.max(np.abs(v))
    psi = q - u*w/2
    return dict(rod_error=rods, min_du=np.min(du), time=time, q4=q4,
                q4_unit=q4/time, fibre=sup(4*F/(b*h)-1),
                polar=sup(4*E*h/(b*du**2)-1), lapse=sup(lapse/time-1),
                shift_phi=sup(w-mean(w))/time,
                shift_psi=sup(psi-mean(psi))/time)
