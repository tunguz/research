"""Shared helpers for the radial-phase study (FLOATING POINT).

Wraps the shooter rp_shoot.cpp (compiled into SCRATCH/librpshoot.so), and provides
  * the scaled frame of NEAR_EXTREMAL_LIMIT.md section 1 (as in the hand-over study, ho_trace.py):
        F = log g = F0 + gamma^(3/2) nu,  U = log(g^2 p) = U0 + gamma^2 mu,  A = (log g, log p) = (F, U - 2F);
  * the centre c(K) = (log m_-, log 2 m_-(1 - m_-)), axis data of the constant profile G = m_-;
  * the phase Theta(A) and the side of the stable curve.
Rays from c(K) are straight in A and in (mu, nu) alike (the frame is affine), so radial monotonicity does
not depend on the frame; the frame only fixes the angular parametrization and the unit of length.
"""
import ctypes
import math
import os
import pathlib

import numpy as np

SCRATCH = pathlib.Path(os.environ.get('RP_SCRATCH', '.'))
_lib = None
KSTAR = 32/729


def lib():
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(str(SCRATCH / 'librpshoot.so'))
        _lib.shot.argtypes = [ctypes.c_double]*5 + [ctypes.c_int, ctypes.c_double, ctypes.POINTER(ctypes.c_double)]
        _lib.constants.argtypes = [ctypes.c_double, ctypes.POINTER(ctypes.c_double)]
        for f in ('set_eta', 'set_hcap', 'set_fmid'):
            getattr(_lib, f).argtypes = [ctypes.c_double]
        _lib.set_frame.argtypes = [ctypes.c_int]
    return _lib


def constants(K):
    out = (ctypes.c_double*4)()
    lib().constants(K, out)
    return tuple(out)


def shot(hi, lo, K, mode=1, smax=40000.0):
    out = (ctypes.c_double*24)()
    lib().shot(hi[0], lo[0], hi[1], lo[1], K, mode, smax, out)
    return np.array(out[:24])


def two_sum(a, b):
    s = a + b
    bb = s - a
    return s, (a - (s - bb)) + (b - bb)


def lower_root(K):
    lo_, hi_ = 1e-12, 1.0/3
    for _ in range(200):
        mm = 0.5*(lo_ + hi_)
        if 8*mm**3*(1 - mm)**2*(1 - 2*mm) < K:
            lo_ = mm
        else:
            hi_ = mm
    return 0.5*(lo_ + hi_)


def Kof(m):
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def K_res(n):
    l = n + 3
    b = 10/(3*l*(l + 1) - 8)
    return Kof((1 - b)/3)


def jacobi_index(K):
    """Real index nu with nu(nu+7) + 28/3 = 10/(3b), b = 1 - 3 m_-(K) (BIFURCATION.md, t = 0)."""
    b = 1 - 3*lower_root(K)
    E = 10/(3*b)
    return (-7 + math.sqrt(49 - 4*(28/3 - E)))/2


class Frame:
    """Scaled frame at level K: A = A_hom + J (mu, nu); centre c(K)."""

    def __init__(self, K):
        self.K = K
        m, gam, om, AK = constants(K)
        self.m, self.gam, self.om = m, gam, om
        F0, U0 = math.log(m), math.log(2*m**3*(1 - m))
        self.Ahom = np.array([F0, U0 - 2*F0])
        a, c = gam**2, gam**1.5
        self.J = np.array([[0.0, c], [a, -2*c]])
        self.Jinv = np.linalg.inv(self.J)
        self.mlow = lower_root(K)
        self.Ac = np.array([math.log(self.mlow), math.log(2*self.mlow*(1 - self.mlow))])
        self.Xc = self.to_scaled(self.Ac)
        self.Adbl = np.array([math.log(1 - 2*m), math.log(gam**4 + 4*m*(1 - 2*m))])
        self.Xdbl = self.to_scaled(self.Adbl)
        self.Xhom = np.zeros(2)

    def to_scaled(self, A):
        return (np.asarray(A) - self.Ahom) @ self.Jinv.T

    def dirA(self, v):
        return self.J @ np.asarray(v)

    def point(self, ang, r):
        """(hi, lo) of A = c + r J e(ang), r in scaled units; hi is c (double), lo the offset."""
        e = np.array([math.cos(ang), math.sin(ang)])
        dA = self.dirA(e)
        return (float(self.Ac[0]), float(self.Ac[1])), (r*dA[0], r*dA[1])

    def eval(self, ang, r, mode=1):
        hi, lo = self.point(ang, r)
        return shot(hi, lo, self.K, mode=mode)
