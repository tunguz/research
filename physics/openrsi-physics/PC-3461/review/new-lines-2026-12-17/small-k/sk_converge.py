"""Convergence of the corner pictures as K -> 0 (floating point).

For each corner chart and K, the largest |sigma_n(kappa; K) - sigma_n(kappa; Kref)| over the lines present at
both levels (matched by kappa) and over orders n = 1..8, and separately for order 0 and for the stable curve.
Kref = the smallest K available. Lines with |kappa - kappa_mid| > W are skipped (W = 9 by default: all; the
corner proper is W = 2), kappa_mid = log 2 for V1 (the ratio of A_dbl), 0 otherwise.
Run: python sk_converge.py LINESDIR [W]
"""
import glob
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import sk_lines_analyze as LA  # noqa: E402


def main():
    d = pathlib.Path(sys.argv[1]); W = float(sys.argv[2]) if len(sys.argv) > 2 else 9.0
    print('window |kappa - kappa_mid| <= %g' % W)
    data = {}
    for f in glob.glob(str(d/'lines_*.npz')):
        K, chart, res = LA.analyze(f, 8)
        data[(chart, K)] = {round(r['kappa'], 6): r for r in res if r}
    for chart in ('V1', 'V2', 'V3'):
        Ks = sorted(K for (c, K) in data if c == chart)
        ref = data[(chart, Ks[0])]
        for K in Ks[1:]:
            cur = data[(chart, K)]
            dev = {'n0': 0.0, 'n1-8': 0.0, 'stable': 0.0}
            for kap, r in cur.items():
                mid = 0.6931 if chart == 'V1' else 0.0
                if kap not in ref or abs(kap - mid) > W:
                    continue
                r0 = ref[kap]
                dev['stable'] = max(dev['stable'], abs(r['sig_s'] - r0['sig_s']))
                for n in range(0, 9):
                    a, b = r['cross'][n], r0['cross'][n]
                    if len(a) == 1 and len(b) == 1:
                        key = 'n0' if n == 0 else 'n1-8'
                        dev[key] = max(dev[key], abs(a[0][0] - b[0][0]))
            print('%s K=%.0e vs %.0e: max |d sigma| order 0 %.4f, orders 1-8 %.4f, stable curve %.4f'
                  % (chart, K, Ks[0], dev['n0'], dev['n1-8'], dev['stable']))


if __name__ == '__main__':
    main()
