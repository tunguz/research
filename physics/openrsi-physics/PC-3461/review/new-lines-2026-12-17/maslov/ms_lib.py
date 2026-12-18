"""Python interface to ms_shoot.cpp (copy of cx_shoot.cpp with exact end geometry). Floating point.

Set MS_LIB to the compiled library (clang++ -O3 -std=c++20 -shared -fPIC ms_shoot.cpp -o libmsshoot.so).
"""
import ctypes
import math
import os

import numpy as np

_lib = None


def lib():
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(os.environ['MS_LIB'])
        dp = ctypes.POINTER(ctypes.c_double)
        _lib.shot3.argtypes = [ctypes.c_double]*4 + [ctypes.c_int, dp]
        _lib.shot3_batch.argtypes = [ctypes.c_int, dp, dp, dp, ctypes.c_double, ctypes.c_int, dp]
        _lib.constants.argtypes = [ctypes.c_double, dp]
    return _lib


def constants(K):
    out = (ctypes.c_double*4)()
    lib().constants(K, out)
    return tuple(out)


def shot(lg, lp, K, want=2, smax=20000.0):
    out = (ctypes.c_double*24)()
    lib().shot3(lg, lp, K, smax, want, out)
    return np.array(out[:24])


def batch(lg, lp, K, want=2, smax=20000.0):
    lg = np.ascontiguousarray(lg, dtype=float)
    lp = np.ascontiguousarray(lp, dtype=float)
    K = np.ascontiguousarray(np.broadcast_to(K, lg.shape), dtype=float)
    n = len(lg)
    out = np.zeros(24*n)
    dp = ctypes.POINTER(ctypes.c_double)
    lib().shot3_batch(n, lg.ctypes.data_as(dp), lp.ctypes.data_as(dp), K.ctypes.data_as(dp), smax, want,
                      out.ctypes.data_as(dp))
    return out.reshape(n, 24)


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
    m = lower_root(K)
    return np.array([math.log(m), math.log(2*m*(1 - m))])


def resonance(n):
    l = n + 3
    b = 10.0/(3*l*(l + 1) - 8)
    return Kfun((1 - b)/3)
