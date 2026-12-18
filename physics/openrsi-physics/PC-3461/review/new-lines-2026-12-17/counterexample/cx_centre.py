"""Fine Cartesian grid around c(K): the order-n sets that are smaller than the first ray sample (near the top
of each order). Counts the components of {It < n + 1} in the box, whether they contain c(K), and the affine
marks (sign changes of d0) on their boundary. Floating point.

Run:  python cx_centre.py K halfwidth N     (needs CX_LIB)
"""
import pathlib
import sys

import numpy as np
from scipy import ndimage

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C  # noqa: E402


def main():
    K, w, N = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    c = C.centre(K)
    xs = np.linspace(-w, w, N)
    V = np.full((N, N), np.nan)
    D = np.full((N, N), np.nan)
    for a, dx in enumerate(xs):
        o = C.batch(np.full(N, c[0] + dx), c[1] + xs + 1e-9, K, want=2)
        V[a] = np.where(o[:, 1] == 2, o[:, 3], np.nan)
        D[a] = o[:, 4]
    print('K=%.8g box c(K) +- %.3g, %dx%d: It in [%.5f, %.5f], It at the node nearest c(K) %.6f'
          % (K, w, N, N, np.nanmin(V), np.nanmax(V), V[N//2, N//2]))
    for L in range(int(np.floor(np.nanmin(V))) + 1, int(np.floor(np.nanmax(V))) + 1):
        lo = V < L
        lab, n = ndimage.label(lo, structure=ndimage.generate_binary_structure(2, 2))
        out = []
        for j in range(1, n + 1):
            m = lab == j
            ring = ndimage.binary_dilation(m) & ~m
            dd = D[ring | m]
            edge = m[0].any() or m[-1].any() or m[:, 0].any() or m[:, -1].any()
            out.append('size %d, contains c(K) %s, touches box edge %s, affine marks %s'
                       % (m.sum(), bool(m[N//2, N//2]), edge, bool(dd.min() < 0 < dd.max())))
        print('  order %d (It < %d): %d component(s): %s' % (L - 1, L, n, '; '.join(out)))


if __name__ == '__main__':
    main()
