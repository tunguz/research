"""Common access to the three phases at a point of the axis plane.  FLOATING POINT.

  'th50', 'th60': Theta of the radial-phase study (rp_shoot.cpp, mid-section fraction f = 0.5 / 0.6, frame 1)
  'it'          : It of the counterexample search (cx_shoot.cpp, half-time section)

Environment: RP_SCRATCH (folder with librpshoot.so), CX_LIB (path of libcxshoot.so).
All points are given in the scaled frame X of the hand-over study, A = A_hom + J X (rp_lib.Frame).
"""
import math
import os
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rp_lib as RL   # noqa: E402
import cx_lib as CL   # noqa: E402

_cur_f = [None]


def set_f(f):
    if _cur_f[0] != f:
        RL.lib().set_fmid(f)
        _cur_f[0] = f


def value(phase, K, A):
    """Phase value at A = (log g, log p); NaN if the shot is not a complete return shot."""
    if phase == 'it':
        o = CL.shot(float(A[0]), float(A[1]), K, want=2)
        return float(o[3]) if o[1] == 2 else float('nan')
    set_f(0.5 if phase == 'th50' else 0.6)
    o = RL.shot((float(A[0]), float(A[1])), (0.0, 0.0), K, mode=1)
    return float(o[4]) if (o[0] == -1 and o[1] == 1) else float('nan')


def full(phase, K, A):
    if phase == 'it':
        return CL.shot(float(A[0]), float(A[1]), K, want=2)
    set_f(0.5 if phase == 'th50' else 0.6)
    return RL.shot((float(A[0]), float(A[1])), (0.0, 0.0), K, mode=1)


def is_return(K, A):
    """Side of the stable curve (cheap side-only shot of cx_shoot); True = return side."""
    if A[0] >= -1e-12:
        return False
    o = CL.shot(float(A[0]), float(A[1]), K, want=0)
    return o[0] == -1


class Level:
    def __init__(self, K):
        self.K = K
        self.fr = RL.Frame(K)
        self.Ac = self.fr.Ac
        self.Xc = self.fr.Xc

    def A(self, X):
        return self.fr.Ahom + self.fr.J @ np.asarray(X)

    def X(self, A):
        return self.fr.to_scaled(A)

    def polar(self, X):
        d = np.asarray(X) - self.Xc
        return math.atan2(d[1], d[0]) % (2*math.pi), float(np.hypot(*d))

    def R(self, ang, r_pt=0.0, r_guess=None, rel=0.02):
        """Distance (scaled) from c(K) to the stable curve along the ray of angle ang, located so that the
        depth R - r_pt is known to the relative accuracy rel (r_pt: radius of the point of interest)."""
        e = np.array([math.cos(ang), math.sin(ang)])
        f = lambda r: is_return(self.K, self.A(self.Xc + r*e))
        if r_guess is None or not np.isfinite(r_guess):
            r_guess = max(1.0, 2*r_pt)
        a = b = r_guess
        if f(a):
            b = a*1.05
            while f(b):
                a = b
                b *= 1.3
                if b > 1e4:
                    return float('nan')
        else:
            a = a/1.05
            while not f(a):
                b = a
                a /= 1.3
                if a < 1e-8:
                    return float('nan')
        if r_pt > a and r_pt < b and f(r_pt):
            a = r_pt
        for _ in range(200):
            if (b - a) <= rel*max(a - r_pt, 1e-16*b):
                break
            c = 0.5*(a + b)
            if c == a or c == b:
                break
            if f(c):
                a = c
            else:
                b = c
        return a
