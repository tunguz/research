"""The three edges of the small-K shooting region: large-ratio passages of types 0, 1, 2 (floating point).

On each census level, every crossing of It = n+1 is converted to jets (g, p, D), D = K/(2gp). On the edge of
type alpha the active jet tends to a universal value and the two small jets are written as
     type 0 (g ~ 1):  eps = sqrt(2g) (p + D),  rho = (D - p)/(D + p),  Lambda = (1 - g)/eps^nu  (AXIS_PARITY 6)
     type 1 (p ~ 1):  eps = g + D,             rho = (D - g)/(D + g),  delta = log p_inf - log p
     type 2 (D ~ 1):  eps = g + p,             rho = (p - g)/(p + g),  delta = log D_inf - log D
For type 0, Lambda -> lambda_n uniformly in rho (AXIS_PARITY 6). For types 1 and 2 the script reports the
active jet near the middle of the edge (|rho| < 0.3) and fits delta ~ c eps^kappa across levels.

Run:  python sk_edges.py CENSUSDIR [more dirs ...] > edges.txt
"""
import glob
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from sk_cross import crossings  # noqa: E402

NU = (math.sqrt(5) - 1)/2


def main():
    files = []
    for d in sys.argv[1:]:
        files += glob.glob(str(pathlib.Path(d)/'K*.npz'))
    data = {}
    for f in files:
        K, c, R = crossings(f, nmax=12)
        if K > 1.1e-3 or K in data:
            continue
        data[K] = R
    Ks = sorted(data, reverse=True)
    print('Type 0 edge (g -> 1): Lambda = (1-g)/eps^nu, eps = sqrt(2g)(p+D), rho = (D-p)/(D+p).')
    print('Columns: K, then per order n: median Lambda on |rho|<0.3 [min,max over |rho|<0.8], eps at rho~0')
    for n in range(0, 9):
        line = []
        for K in Ks:
            R = data[K]; r = R[R[:, 0] == n]
            lg, lp, lD = r[:, 4], r[:, 5], r[:, 6]
            g, p, D = np.exp(lg), np.exp(lp), np.exp(lD)
            eps = np.sqrt(2*g)*(p + D); rho = (D - p)/(D + p)
            sel = (lg > lp) & (lg > lD) & (eps < 0.2)
            Lam = (1 - g)/eps**NU
            mid = sel & (np.abs(rho) < 0.3); wide = sel & (np.abs(rho) < 0.8)
            if mid.sum() == 0:
                line.append('%.0e: -' % K); continue
            j = np.argmin(np.where(sel, np.abs(rho), 9))
            line.append('%.0e: %.4f [%.4f,%.4f] e=%.1e' % (K, np.median(Lam[mid]), Lam[wide].min(), Lam[wide].max(), eps[j]))
        print('n=%d  ' % n + ' | '.join(line))
    for typ, act in ((1, 'p'), (2, 'D')):
        print()
        print('Type %d edge (%s active): median log %s on |rho|<0.3, with eps = sum of the two small jets at rho~0' % (typ, act, act))
        for n in range(0, 9):
            line = []
            for K in Ks:
                R = data[K]; r = R[R[:, 0] == n]
                lg, lp, lD = r[:, 4], r[:, 5], r[:, 6]
                g, p, D = np.exp(lg), np.exp(lp), np.exp(lD)
                if typ == 1:
                    sel = (lp > lg) & (lp > lD); a, b, la = g, D, lp
                else:
                    sel = (lD > lg) & (lD > lp); a, b, la = g, p, lD
                eps = a + b; rho = (b - a)/(b + a)
                mid = sel & (np.abs(rho) < 0.3)
                if mid.sum() == 0:
                    line.append('%.0e: -' % K); continue
                line.append('%.0e: %.4f (e=%.1e)' % (K, np.median(la[mid]), np.median(eps[mid])))
            print('n=%d  ' % n + ' | '.join(line))


if __name__ == '__main__':
    main()
