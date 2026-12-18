"""Folds of the chart (kappa, V) (idea D) on each fixed-K circle, with a persistence filter. FLOATING POINT.

Sign of the Jacobian D = V_a kappa_t - V_t kappa_a along the kappa > 1 half (frames of ms_chart.py); sign runs
shorter than 3 points are treated as noise. Also reports the distance in log kappa from each fold to the nearest
extremum of log kappa on the circle.

Run:  python ms_folds.py DATA_DIR n [n ...]
"""
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_chart import surface_points, Dmat  # noqa: E402


def runs_filter(s, minrun=3):
    s = s.copy()
    changed = True
    while changed:
        changed = False
        k = 0
        while k < len(s):
            j = k
            while j < len(s) and s[j] == s[k]:
                j += 1
            if j - k < minrun and 0 < k and j < len(s):
                s[k:j] = s[k - 1]; changed = True
            k = j
    return s


def main():
    d = pathlib.Path(sys.argv[1])
    for n in [int(x) for x in sys.argv[2:]]:
        files = sorted(d.glob('ms_K*_n%d.npz' % n), key=lambda p: float(p.stem.split('_')[1][1:]))
        P = surface_points(files)
        D, W = Dmat(P, 'B', (0.0, 0.0, 0.0))
        rows = []
        for K in np.unique(P[:, 0]):
            sel = np.where((P[:, 0] == K) & (P[:, 1] == 0))[0]
            o = sel[np.argsort(P[sel, 2])]
            s = runs_filter(np.sign(D[o]))
            ch = np.where(s[1:] != s[:-1])[0]
            lk = P[o, 13]
            dl = np.diff(lk)
            ext = np.where(dl[:-1]*dl[1:] < 0)[0] + 1
            dist = [float(np.min(np.abs(lk[ext] - lk[c]))) if len(ext) else float('nan') for c in ch]
            rows.append((K, len(ch), len(ext), max(dist) if dist else float('nan')))
        nf = [r[1] for r in rows]
        print('order %2d: %2d levels; folds on the kappa > 1 half per level: min %d, max %d; all odd: %s; '
              'extrema of log kappa per level: %s; largest |log kappa(fold) - log kappa(nearest extremum)|: %.3f'
              % (n, len(rows), min(nf), max(nf), all(f % 2 == 1 for f in nf),
                 sorted(set(r[2] for r in rows)), np.nanmax([r[3] for r in rows])))
        bad = [r for r in rows if r[1] % 2 == 0 or r[1] != r[2]]
        if bad:
            print('          levels where folds != extrema: %s' % ', '.join('%g (%d folds, %d extrema)' % (r[0], r[1], r[2])
                                                                          for r in bad))


if __name__ == '__main__':
    main()
