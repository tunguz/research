"""The interior of the small-K region: It on circles of fixed log-radius rho around c(K) (floating point).

For each census level and rho = 0.5, 1, 2, 3, 4, 6 (absolute, in A = (log g, log p)), interpolates It on every
ray at that distance from c(K) (if inside the return region) and reports min, max and the deviation from
It(c(K)). Also It at the first ray sample (rho_s/48). Run: python sk_interior.py CENSUSDIR [more dirs]
"""
import glob
import math
import pathlib
import sys

import numpy as np


def main():
    files = []
    for d in sys.argv[1:]:
        files += glob.glob(str(pathlib.Path(d)/'K*.npz'))
    seen = {}
    for f in files:
        z = dict(np.load(f)); K = float(z['K'])
        if K in seen or K > 1.1e-3:
            continue
        seen[K] = z
    print('K, It at c(K) (first samples, mean), then for rho = 0.5,1,2,3,4,6: [min, max] of It - It_c over rays inside the region, and the share of rays inside')
    for K in sorted(seen, reverse=True):
        z = seen[K]
        It = np.where(z['out'][:, :, 1] == 2, z['out'][:, :, 3], np.nan)
        rho = z['rho_s'][:, None] - z['dist']
        Itc = np.nanmean(It[:, 0])
        cells = []
        for R in (0.5, 1, 2, 3, 4, 6):
            vals = []
            for i in range(len(z['theta'])):
                g = ~np.isnan(It[i])
                if R < rho[i][g][-1]:
                    vals.append(np.interp(R, rho[i][g], It[i][g]))
            vals = np.array(vals) - Itc
            cells.append('%.1f:[%+.4f,%+.4f](%d%%)' % (R, vals.min(), vals.max(), 100*len(vals)//len(z['theta'])) if len(vals) else '%.1f: -' % R)
        print('%.0e  Itc=%.5f  ' % (K, Itc) + ' '.join(cells))


if __name__ == '__main__':
    main()
