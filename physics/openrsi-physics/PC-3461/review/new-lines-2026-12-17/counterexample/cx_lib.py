"""Python interface to cx_shoot.cpp (floating point, long double inside).

Set CX_LIB to the compiled library (default: libcxshoot.so next to this file, else SCRATCH/code).
"""
import ctypes
import math
import os
import pathlib

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
_lib = None


def lib():
    global _lib
    if _lib is None:
        path = os.environ.get('CX_LIB', str(HERE / 'libcxshoot.so'))
        _lib = ctypes.CDLL(path)
        dp = ctypes.POINTER(ctypes.c_double)
        _lib.shot2.argtypes = [ctypes.c_double]*6 + [ctypes.c_int, dp]
        _lib.shot2_batch.argtypes = [ctypes.c_int, dp, dp, ctypes.c_double, ctypes.c_double, ctypes.c_int, dp]
        _lib.constants.argtypes = [ctypes.c_double, dp]
    return _lib


def constants(K):
    out = (ctypes.c_double*4)()
    lib().constants(K, out)
    return tuple(out)          # m, gamma, omega, A(K)


def shot(lg, lp, K, want=2, smax=20000.0, lo=(0.0, 0.0)):
    out = (ctypes.c_double*16)()
    lib().shot2(lg, lo[0], lp, lo[1], K, smax, want, out)
    return np.array(out[:16])


def batch(lg, lp, K, want=2, smax=20000.0):
    lg = np.ascontiguousarray(lg, dtype=float)
    lp = np.ascontiguousarray(lp, dtype=float)
    n = len(lg)
    out = np.zeros(16*n)
    dp = ctypes.POINTER(ctypes.c_double)
    lib().shot2_batch(n, lg.ctypes.data_as(dp), lp.ctypes.data_as(dp), K, smax, want, out.ctypes.data_as(dp))
    return out.reshape(n, 16)


def Kfun(m):
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def lower_root(K):
    lo, hi = 1e-12, 1.0/3
    for _ in range(200):
        mm = 0.5*(lo + hi)
        if Kfun(mm) < K:
            lo = mm
        else:
            hi = mm
    return 0.5*(lo + hi)


def centre(K):
    """Axis data c(K) = (log m_-, log 2 m_-(1 - m_-)) of the lower homogeneous state."""
    m = lower_root(K)
    return np.array([math.log(m), math.log(2*m*(1 - m))])


def resonance(n):
    l = n + 3
    b = 10.0/(3*l*(l + 1) - 8)
    m = (1 - b)/3
    return Kfun(m)


def depth(n, K):
    m, gam, om, _ = constants(K)
    return math.exp(-(n + 1)*math.pi*gam/om)


KSTAR = 32.0/729
