"""Helpers for the comparison (Hellmann-Feynman) study. FLOATING POINT.

* ctypes wrapper of hf_shoot.cpp (library path in the environment variable HF_LIB);
* truncated Taylor-series arithmetic on the dense grid (each grid row carries the first NOUT Taylor coefficients
  in proper distance s of r, G, A, u, v, q, x);
* the Robin eigenvalues lambda_n (I(lambda_n) = n + 1) and their eigenfunctions Y = q^{1/2} v_lambda;
* matched-time variations of the Liouville potential (README section 3) and the Hellmann-Feynman integrals.

Notation as in the README: V = (35/2)G - 5/2 - (35/16) r^2; a time variable tau(s) with tau_s = T(s) > 0 gives the
Liouville potential  Vt(tau) = F(s(tau)),  F = V_T / T^2,  V_T = V - T''/(2T) + (3/4)(T'/T)^2 (derivatives in s);
along a family (parameter rho) the matched variation is  calV = T^2 (d_rho F|_s + F_s xi),  xi = -d_rho tau|_s / T,
and  d lambda * int Y^2 ds = - int calV Y^2 ds - Y(S)^2 T(S) d beta_t,   beta_t = beta/T + T'/(2 T^2)  at the cut.
"""
import ctypes
import math
import os

import numpy as np

NOUT = 5
ROW = 1 + 7*NOUT
KSTAR = 32/729
IR, IG, IA, IU, IV, IQ, IX = range(7)

_lib = None


def lib():
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(os.environ['HF_LIB'])
        D = ctypes.c_double
        P = ctypes.POINTER(ctypes.c_double)
        _lib.shot.argtypes = [D]*5 + [ctypes.c_int, D, P]
        _lib.constants.argtypes = [D, P]
        _lib.shot_dense.argtypes = [D]*7 + [ctypes.c_int, P, P]
        _lib.mode_dense.argtypes = [D, D, ctypes.c_int, P, P]
        if hasattr(_lib, 'mode_right'):
            _lib.mode_right.argtypes = [D, D, ctypes.c_int, P, P]
        for f in ('set_eta', 'set_hcap', 'set_fmid'):
            getattr(_lib, f).argtypes = [D]
        _lib.set_frame.argtypes = [ctypes.c_int]
    return _lib


def constants(K):
    out = (ctypes.c_double*4)()
    lib().constants(K, out)
    return tuple(out)


def shot(hi, lo, K, mode=1, smax=40000.0):
    """The radial-phase shot (Theta = out[4], I = out[2], side out[0], status out[1])."""
    out = (ctypes.c_double*24)()
    lib().shot(hi[0], lo[0], hi[1], lo[1], K, mode, smax, out)
    return np.array(out[:24])


class Dense:
    """One dense shot. Attributes: meta (out array), s (grid), C (n, 7, NOUT) Taylor coefficients."""

    def __init__(self, hi, lo, K, ds=0.01, smax=4000.0):
        maxgrid = int(smax/ds) + 10
        self.ds = ds
        self.K = K
        out = (ctypes.c_double*20)()
        buf = np.zeros(maxgrid*ROW)
        lib().shot_dense(hi[0], lo[0], hi[1], lo[1], K, smax, ds, maxgrid, out,
                         buf.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        self.meta = np.array(out[:20])
        self.ok = self.meta[1] == 1 and self.meta[0] == -1 and self.meta[18] == 0
        ng = int(self.meta[8])
        g = buf[:ng*ROW].reshape(ng, ROW)
        self.s = g[:, 0].copy()
        self.C = g[:, 1:].reshape(ng, 7, NOUT).copy()
        self.I0 = self.meta[2]
        self.S = self.meta[3]
        self.hR = self.meta[4]
        self.beta = self.meta[5]
        self.s0 = self.meta[6]
        self.j0 = int(round(self.s[0]/ds)) if ng else 0

    # the mode routines act on the shot stored last in the library: call them right after construction
    def mode_I(self, lam):
        out = (ctypes.c_double*6)()
        lib().mode_dense(lam, self.ds, 0, out, None)
        return out[0]

    def mode_grid(self, lam):
        n = len(self.s)
        out = (ctypes.c_double*6)()
        buf = np.zeros(n*3)
        lib().mode_dense(lam, self.ds, n, out, buf.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        g = buf.reshape(n, 3)
        return np.array(out[:6]), g


def right_mode(D, lam=0.0):
    """the right regular (Robin) lambda-mode Y_R = q^{1/2} v on the grid of D (arbitrary positive scale).
    D must be the shot stored last in the library."""
    n = len(D.s)
    out = (ctypes.c_double*4)()
    buf = np.zeros(n*3)
    lib().mode_right(lam, D.ds, n, out, buf.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    g = buf.reshape(n, 3)
    q = D.C[:, IQ, 0]
    lsc = g[:, 2] + 0.5*np.log(q)
    ref = np.max(lsc + np.log(np.abs(g[:, 1]) + 1e-300))
    Y = g[:, 1]*np.exp(lsc - ref)
    # value at the cut on the same scale: (u, v) = (32, h_R)/|.| with log-scale 0
    qS = D.meta[12]
    YS = D.hR/math.hypot(32, D.hR)*math.exp(0.5*math.log(qS) - ref)
    return Y, YS


# ------------------------------------------------------------------ truncated series (last axis = coefficients)
def smul(a, b):
    n = a.shape[-1]
    c = np.zeros(np.broadcast(a, b).shape)
    for k in range(n):
        c[..., k] = sum(a[..., i]*b[..., k - i] for i in range(k + 1))
    return c


def sinv(a):
    n = a.shape[-1]
    c = np.zeros(a.shape)
    c[..., 0] = 1/a[..., 0]
    for k in range(1, n):
        c[..., k] = -sum(a[..., i]*c[..., k - i] for i in range(1, k + 1))/a[..., 0]
    return c


def sdiv(a, b):
    return smul(a, sinv(b))


def sder(a):
    n = a.shape[-1]
    return np.stack([(k + 1)*a[..., k + 1] for k in range(n - 1)], axis=-1)


def sconst(x, n, like):
    c = np.zeros(like.shape[:-1] + (n,))
    c[..., 0] = x
    return c


def strunc(a, n):
    return a[..., :n]


def seval(a, t):
    """value of the series at offset t"""
    return sum(a[..., k]*t**k for k in range(a.shape[-1]))


def sshift(a, t):
    """re-expand at offset t (exact for the truncated polynomial)"""
    n = a.shape[-1]
    b = a.copy()
    for i in range(n):
        for j in range(n - 2, i - 1, -1):
            b[..., j] = b[..., j] + t*b[..., j + 1]
    return b


def V_series(C):
    r, G = C[:, IR], C[:, IG]
    return 35/2*G - 5/2*sconst(1.0, NOUT, r) - 35/16*smul(r, r)


# ------------------------------------------------------------------ eigenvalues
def eig(D, n, lam0=0.0, tol=1e-12, maxit=200):
    """lambda_n of the Robin problem: I(lambda) = n + 1 (I increasing). D must be the shot stored last."""
    target = n + 1
    f = lambda lam: D.mode_I(lam) - target
    a, fa = lam0, f(lam0)
    if fa == 0:
        return a
    step = 0.25
    b, fb = a, fa
    for _ in range(80):
        b = a + (step if fa < 0 else -step)
        fb = f(b)
        if np.sign(fb) != np.sign(fa):
            break
        a, fa = b, fb
        step *= 1.6
    else:
        return float('nan')
    # Brent-like: Illinois regula falsi with bisection safeguard
    lo, flo, hi, fhi = (a, fa, b, fb) if a < b else (b, fb, a, fa)
    side = 0
    for _ in range(maxit):
        c = hi - fhi*(hi - lo)/(fhi - flo)
        if not (lo < c < hi):
            c = 0.5*(lo + hi)
        fc = f(c)
        if fc == 0 or hi - lo < tol*max(1.0, abs(c)):
            return c
        if np.sign(fc) == np.sign(flo):
            lo, flo = c, fc
            if side == -1:
                fhi *= 0.5
            side = -1
        else:
            hi, fhi = c, fc
            if side == 1:
                flo *= 0.5
            side = 1
    return 0.5*(lo + hi)


def eigfun(D, lam):
    """Y = q^{1/2} v_lambda on the grid (arbitrary scale), and Y(S), Y'(S) at the cut (same scale)."""
    out, g = D.mode_grid(lam)
    q = D.C[:, IQ, 0]
    # common scale: divide by the largest log-scale to avoid overflow
    lsc = g[:, 2] + 0.5*np.log(q)
    ref = np.max(lsc + np.log(np.abs(g[:, 1]) + 1e-300))
    Y = g[:, 1]*np.exp(lsc - ref)
    uS, vS, lS = out[1], out[2], out[3]
    qS = D.meta[12]
    rS = D.meta[13]
    YS = vS*math.exp(lS + 0.5*math.log(qS) - ref)
    YpS = (10*uS - 1.25*rS*vS)*math.exp(lS + 0.5*math.log(qS) - ref)
    return Y, YS, YpS, out[0]


def simpson(y, dx):
    n = len(y)
    if n < 3:
        return float(np.sum(y)*dx)
    if n % 2 == 0:
        return simpson(y[:-1], dx) + 0.5*dx*(y[-2] + y[-1])
    return float(dx/3*(y[0] + y[-1] + 4*y[1:-1:2].sum() + 2*y[2:-1:2].sum()))
