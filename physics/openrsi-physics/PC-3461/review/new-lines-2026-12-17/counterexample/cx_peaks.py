"""Validation of the phase It against the known peaks: the minimum of It(., K) equals n + 1 exactly at the top
K of order n (K_n at even n, where the order-n circle collapses onto c(K); the odd peak M_n of odd_maxima.csv at
odd n, at a non-affine profile). Floating point.

For each n, bisect in K on  min_A It(A, K) - (n + 1),  with the minimum found by Nelder-Mead from c(K).

Run:  python cx_peaks.py n1,n2,...      (needs CX_LIB)
"""
import math
import pathlib
import sys

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C  # noqa: E402

ODD_PEAKS = {1: 0.038491635135752570366, 3: 0.042765680381846740452, 5: 0.043524365232789486613,
             7: 0.043739384700836270265}       # odd_maxima.csv (rational enclosures, rounded here)


def It(A, K):
    o = C.shot(A[0], A[1], K, want=2)
    return o[3] if o[1] == 2 else np.nan, o[4]


def itmin(K, A0):
    f = lambda A: (lambda v: 1e3 if np.isnan(v) else v)(It(A, K)[0])
    best = None
    for sc in (2e-2, 2e-3):
        simplex = np.array([A0, A0 + [sc, 0], A0 + [0, sc]])
        r = minimize(f, A0, method='Nelder-Mead',
                     options=dict(initial_simplex=simplex, xatol=1e-11, fatol=1e-14, maxiter=2000))
        if best is None or r.fun < best.fun:
            best = r
        A0 = r.x
    return best.fun, best.x, It(best.x, K)[1]


def main():
    for n in [int(x) for x in sys.argv[1].split(',')]:
        Kn = C.resonance(n)
        target = ODD_PEAKS.get(n, Kn)
        lo, hi = target*(1 - 3e-3), min(target*(1 + 3e-3), C.KSTAR*(1 - 1e-12))
        A = C.centre(lo)
        vlo, A, _ = itmin(lo, C.centre(lo))
        vhi, Ahi, _ = itmin(hi, C.centre(hi))
        assert vlo < n + 1 < vhi, (n, vlo, vhi)
        for _ in range(40):
            mid = 0.5*(lo + hi)
            v, Am, d0 = itmin(mid, A)
            if v < n + 1:
                lo, A = mid, Am
            else:
                hi = mid
            if hi - lo < 1e-13:
                break
        Kp = 0.5*(lo + hi)
        v, Am, d0 = itmin(Kp, A)
        c = C.centre(Kp)
        print('n=%d: min It = n+1 at K = %.13f; expected %s = %.13f (relative difference %.1e); '
              'minimiser at distance %.2e from c(K), d0 there %+.2e'
              % (n, Kp, 'M_n' if n in ODD_PEAKS else 'K_n', target, Kp/target - 1, np.linalg.norm(Am - c), d0),
              flush=True)


if __name__ == '__main__':
    main()
