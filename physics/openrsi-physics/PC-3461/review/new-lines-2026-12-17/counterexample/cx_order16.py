"""The order-16 anomaly of the limit study (review/depth-program-2026-12-17/limit/README.md, 3.3): 3 instead
of 2 sign changes of e_L on the order-16 fibers at tau = 5, 17.5, 25. Floating point.

Each fiber of exp2_upper.py starts exactly at a Kerr vertex (e_L = 0) and is followed until it returns within
1.2 steps of the start. np.sign(0) = 0, so the start contributes one "sign change" (0 -> +) and the other Kerr
vertex a second one. If the last point steps over the starting vertex, e_L there has the sign of the first
points and a third change is counted. This script checks, for every level, whether the last point lies on
the first segments of the trace (overlap) and what sign e_L has there.

Run:  python cx_order16.py path/to/exp2_fibers_n16.npz
"""
import sys

import numpy as np


def main():
    z = np.load(sys.argv[1], allow_pickle=True)
    keys = list(z['keys'])
    print('n = %d; columns of X: (gL, uL, aL, eL, gR, uR, aR, c); e_L = column 3' % int(z['n']))
    for tau in z['taus']:
        X = z['X_' + str(tau)]
        O = z['obs_' + str(tau)]
        eL = X[:, 3]
        ch = np.where(np.abs(np.diff(np.sign(eL))) > 0)[0]
        S = np.std(X, axis=0) + 1e-300
        P = X[-1]/S
        best = np.inf
        for j in range(10):
            A, B = X[j]/S, X[j + 1]/S
            t = np.clip(np.dot(P - A, B - A)/np.dot(B - A, B - A), 0, 1)
            best = min(best, np.linalg.norm(P - (A + t*(B - A))))
        first = np.linalg.norm((X[1] - X[0])/S)
        orders = sorted(set(O[:, keys.index('order')].astype(int)))
        print('tau %6.2f points %5d  sign changes of e_L %d at indices %s  e_L[0] = %g  e_L[-1] = %+.3g  '
              'distance of the last point to the first 10 segments / first step = %.1e  orders %s'
              % (tau, len(X), len(ch), [int(c) for c in ch], eL[0], eL[-1], best/first, [int(o) for o in orders]))


if __name__ == '__main__':
    main()
