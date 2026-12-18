"""Monotonicity of It along the limiting lines of the corner charts, at all levels (floating point).

For every line file: lines on which It decreases between consecutive samples (above the first sample), the
largest decrease, the It range of each decreasing run and its distance to the nearest integer, and the
deepest It reached (samples within 10^-11 rho_s of the stable curve ignored).
Run: python sk_lines_mono.py LINESDIR
"""
import glob
import math
import pathlib
import sys

import numpy as np


def main():
    for f in sorted(glob.glob(str(pathlib.Path(sys.argv[1])/'lines_*.npz'))):
        z = dict(np.load(f)); K = float(z['K']); chart = str(z['chart'])
        nl = len(z['kappa']); dec_lines = 0; runs = []; deep = []
        for i in range(nl):
            if not z['ok'][i]:
                continue
            d = z['dist'][i]; o = z['out'][i]; rs = z['rho_s'][i]
            g = (~np.isnan(d)) & (o[:, 1] == 2) & (d >= 1e-11*rs)
            It = o[g, 3]
            deep.append(It[-1])
            k = 0; had = False
            while k < len(It) - 1:
                if It[k + 1] < It[k]:
                    k1 = k
                    while k < len(It) - 1 and It[k + 1] < It[k]:
                        k += 1
                    hi, lo = It[k1], It[k]
                    if hi - lo > 1e-9:
                        had = True
                        cross = math.floor(lo) != math.floor(hi)
                        marg = 0.0 if cross else min(lo - math.floor(lo), math.ceil(hi) - hi)
                        runs.append((marg, lo, hi, z['kappa'][i]))
                else:
                    k += 1
            dec_lines += had
        runs.sort()
        big = max((r[2] - r[1] for r in runs), default=0.0)
        print('%s K=%.0e: lines with a decrease %d/%d; largest decrease %.2e; closest to an integer: %s; deepest It min over lines %.2f'
              % (chart, K, dec_lines, nl, big,
                 [(round(r[0], 4), round(r[1], 4), round(r[2], 4), round(r[3], 3)) for r in runs[:3]], min(deep)))


if __name__ == '__main__':
    main()
