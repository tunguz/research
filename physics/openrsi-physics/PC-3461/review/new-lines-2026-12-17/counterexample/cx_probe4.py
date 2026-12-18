"""Probe 4 of the strategy note: near-coincidences of (K, slope ratio, length) within one order at small K.
Floating point.

Along each fixed-K order-n curve of the ray census (one crossing per ray, in ray order) interpolate the axis
data A, the slope ratio log(k_R/k_L) and the volume length x_cut, and compare the motion of the projection
(log k, log x_cut) with the motion of A between consecutive crossings. A small ratio means that the chart by
(slope ratio, length) degenerates although the profiles move.

Run:  python cx_probe4.py SCRATCH K1,K2,... [subdir]
"""
import math
import pathlib
import sys

import numpy as np


def main():
    scratch = pathlib.Path(sys.argv[1])
    sub = sys.argv[3] if len(sys.argv) > 3 else 'census'
    for K in sys.argv[2].split(','):
        z = np.load(scratch/sub/('K%s.npz' % K))
        out, th, dist, rho_s, c = z['out'], z['theta'], z['dist'], z['rho_s'], z['c']
        It = np.where(out[:, :, 1] == 2, out[:, :, 3], np.nan)
        for n in range(4, 8):
            P = []
            for i in range(len(th)):
                v = It[i] - (n + 1)
                g = ~np.isnan(v)
                vv = v[g]
                s = np.sign(vv)
                ch = np.where(s[1:]*s[:-1] < 0)[0]
                if len(ch) != 1:
                    continue
                k = ch[0]
                idx = np.where(g)[0]
                k0, k1 = idx[k], idx[k + 1]
                w = vv[k]/(vv[k] - vv[k + 1])
                lerp = lambda a, b: a + w*(b - a)
                rho = rho_s[i] - lerp(dist[i, k0], dist[i, k1])
                A = c + rho*np.array([math.cos(th[i]), math.sin(th[i])])
                P.append((A[0], A[1], lerp(out[i, k0, 5], out[i, k1, 5]), math.log(lerp(out[i, k0, 8], out[i, k1, 8]))))
            P = np.array(P)
            dA = np.hypot(*np.diff(P[:, :2], axis=0).T)
            dP = np.hypot(*np.diff(P[:, 2:], axis=0).T)
            r = dP/dA
            j = int(np.argmin(r))
            jm = int(np.argmax(P[:, 2]))
            print('K=%s n=%d: |d(log k, log x)|/|dA| median %.3g, min %.3g at log k = %.2f (max log k on the curve %.2f '
                  'at crossing %d, minimum at crossing %d of %d)' % (K, n, np.median(r), r[j], P[j, 2], P[jm, 2], jm, j,
                                                                       len(P)))


if __name__ == '__main__':
    main()
