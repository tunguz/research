"""Summarize the dense radial checks written by ho_rays_dense.py (SCRATCH/ho_dense_K*.npz). Floating point.

For each checked level: number of rays (on the traced curve / extra rays on interpolated chords near A_dbl),
the orders that meet every on-curve ray exactly once, the orders that meet every ray exactly once, and the
crossing counts on the extra rays for the orders that fail there.

Run:  python3 ho_dense_summary.py SCRATCH OUT
"""
import glob
import pathlib
import sys

import numpy as np

import ho_analysis as H


def main():
    scr, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    lines = ['# dense radial checks (floating point): 16 samples/decade from 1e-11, 500 linear samples per ray',
             '# K  rays(on-curve/extra)  N(K)  orders single on all on-curve rays  orders single on all rays  '
             'extra-ray counts {order: [#0, #1, #2, ...]} for orders failing there']
    for f in sorted(glob.glob(str(scr / 'ho_dense_K*.npz'))):
        K = float(f.split('_K')[1][:-4])
        z = np.load(f, allow_pickle=True)
        c, t = z['counts'], z['tags']
        extra = np.array([x[3] == 1.0 for x in t])
        onc = ~extra
        nmax = c.shape[1] - 1
        N = next(n for n in range(0, 10**4) if K <= H.Kn(n))
        g_on = [n for n in range(N, nmax + 1) if np.all(c[onc, n] == 1)]
        g_all = [n for n in range(N, nmax + 1) if np.all(c[:, n] == 1)]
        fails = {n: np.bincount(c[extra, n]).tolist() for n in range(N, nmax + 1) if not np.all(c[extra, n] == 1)}
        lines.append('%.7g  %d/%d  %d  %s  %s  %s' % (
            K, onc.sum(), extra.sum(), N,
            '%d..%d (%s)' % (g_on[0], g_on[-1], 'all' if len(g_on) == nmax - N + 1 else 'with holes'),
            '%d..%d' % (g_all[0], max(n for n in g_all if all(m in g_all for m in range(g_all[0], n + 1)))),
            fails))
    (out / 'ho_dense_checks.txt').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
