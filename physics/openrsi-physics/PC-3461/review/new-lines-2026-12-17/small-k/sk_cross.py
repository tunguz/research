"""Crossings of the integer levels It = n+1 on every ray of a census file, with the jets (g, p, D). Floating point.

Usage (module):  from sk_cross import crossings;  rows = crossings(npzfile)
Each row: (n, ray index, theta, rho, log g, log p, log D, d0 at the crossing, rho_s).
Linear interpolation of It between consecutive samples (the census refines until |dIt| <= 0.2).
Samples closer than 10^-11 rho_s to the stable curve are ignored, as in cx_analyze.py.
"""
import math
import numpy as np

UCUT = 11.0


def crossings(path, nmax=40):
    z = dict(np.load(path))
    K = float(z['K']); c = z['c']; th = z['theta']; rs = z['rho_s']; dist = z['dist']; out = z['out']
    It = np.where(out[:, :, 1] == 2, out[:, :, 3], np.nan)
    It = np.where(dist >= 10.0**(-UCUT)*rs[:, None], It, np.nan)
    rows = []
    for i in range(len(th)):
        e = np.array([math.cos(th[i]), math.sin(th[i])])
        good = ~np.isnan(It[i])
        v = It[i][good]; rho = (rs[i] - dist[i])[good]; d0 = out[i, :, 4][good]
        for n in range(nmax):
            L = n + 1
            s = np.sign(v - L)
            ch = np.where(s[1:]*s[:-1] < 0)[0]
            for k in ch:
                w = (L - v[k])/(v[k + 1] - v[k])
                r = rho[k] + w*(rho[k + 1] - rho[k])
                A = c + r*e
                lD = math.log(K/2) - A[0] - A[1]
                rows.append((n, i, th[i], r, A[0], A[1], lD, d0[k] + w*(d0[k + 1] - d0[k]), rs[i]))
    return K, c, np.array(rows)
