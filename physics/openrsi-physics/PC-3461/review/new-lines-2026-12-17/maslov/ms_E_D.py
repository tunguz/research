"""Direct tests of ideas D and E on the attached order surfaces, modulo reversal. FLOATING POINT.

Every unordered profile has exactly one reading with slope ratio kappa >= 1, so the half of each fixed-K order
circle with kappa > 1 ("main half") represents the profiles modulo reversal. In the plane (log kappa, log ell):
  * E (uniqueness from (K, kappa, ell)) on the attached family  <=>  each fixed-K main-half curve is injective:
    we count self-intersections of the polygon (non-adjacent segments);
  * D (K a graph over (kappa, ell))  =>  main-half curves of different K do not meet: we count intersections
    between the curves of consecutive sampled levels;
  * folds of the chart (kappa, V) on the surface: sign changes of the Jacobian D_B = V_a k_t - V_t k_a (with the
    reversal-oriented frames of ms_chart.py) along each main half.

Run:  python ms_E_D.py DATA_DIR n [n ...]
"""
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_chart import surface_points, Dmat  # noqa: E402


def main_half(z):
    out, th, c = z['out'], z['th'], z['c']
    lk = out[:, 16]
    N = len(lk)
    main = lk > 0
    m = main.astype(int)
    starts = np.where((m == 1) & (np.roll(m, 1) == 0))[0]
    if main.all():
        thp = np.arctan2(np.log(out[:, 7]) - c[1], np.log(out[:, 6]) - c[0]) % (2*math.pi)
        starts = np.array([int(np.searchsorted(th, float(np.median(thp)))) % N])
    if len(starts) != 1:
        return None
    order = np.roll(np.arange(N), -starts[0]); order = order[main[order]]
    return np.column_stack([lk[order], np.log(out[order, 17])])


def seg_intersections(P, Q, same):
    """intersections between polyline segments of P and Q (open polylines); same: skip adjacent pairs"""
    a0, a1 = P[:-1], P[1:]
    b0, b1 = Q[:-1], Q[1:]
    hits = []
    for i in range(len(a0)):
        d = a1[i] - a0[i]
        e = b1 - b0
        den = d[0]*e[:, 1] - d[1]*e[:, 0]
        w = b0 - a0[i]
        with np.errstate(divide='ignore', invalid='ignore'):
            s = (w[:, 0]*e[:, 1] - w[:, 1]*e[:, 0])/den
            u = (w[:, 0]*d[1] - w[:, 1]*d[0])/den
        ok = (den != 0) & (s > 0) & (s < 1) & (u > 0) & (u < 1)
        if same:
            idx = np.arange(len(b0))
            ok &= np.abs(idx - i) > 1
            ok &= idx > i
        for j in np.where(ok)[0]:
            hits.append((i, int(j), a0[i] + s[j]*d))
    return hits


def main():
    d = pathlib.Path(sys.argv[1])
    for n in [int(x) for x in sys.argv[2:]]:
        files = sorted(d.glob('ms_K*_n%d.npz' % n), key=lambda p: float(p.stem.split('_')[1][1:]))
        curves = []
        for f in files:
            z = dict(np.load(f))
            H = main_half(z)
            if H is not None:
                curves.append((float(z['K']), H))
        selfx = [(K, seg_intersections(H, H, True)) for K, H in curves]
        nself = sum(len(h) for _, h in selfx)
        print('order %d: %d levels' % (n, len(curves)))
        print('  E: self-intersections of fixed-K main-half curves (log kappa, log ell): total %d' % nself)
        for K, h in selfx:
            if h:
                print('     K=%g: %d at %s' % (K, len(h), ', '.join('(%.4f, %.4f) between points %d and %d'
                                                                 % (p[0], p[1], i, j) for i, j, p in h[:4])))
        cross = []
        for (K1, H1), (K2, H2) in zip(curves[:-1], curves[1:]):
            h = seg_intersections(H1, H2, False)
            cross.append((K1, K2, h))
        print('  D: intersections between main-half curves of consecutive levels: %s'
              % ', '.join('%g/%g:%d' % (a, b, len(h)) for a, b, h in cross if h) if any(h for _, _, h in cross)
              else '  D: no intersection between main-half curves of consecutive levels')
        for a, b, h in cross:
            if h:
                print('     %g/%g at log kappa = %s' % (a, b, ', '.join('%.3f' % p[0] for _, _, p in h[:6])))
        # folds of the (kappa, V) chart on the main half, from the oriented frames
        P = surface_points(files)
        D, W = Dmat(P, 'B', (0.0, 0.0, 0.0))
        rows = []
        for K in np.unique(P[:, 0]):
            for half in (0, 1):
                sel = np.where((P[:, 0] == K) & (P[:, 1] == half))[0]
                o = sel[np.argsort(P[sel, 2])]
                s = np.sign(D[o])
                ch = np.where(s[1:] != s[:-1])[0]
                rows.append((K, half, len(ch), [round(float(P[o[k], 13]), 2) for k in ch]))
        print('  folds of the (kappa, V) chart (sign changes of its Jacobian) per level, main half | image half:')
        for K in np.unique(P[:, 0]):
            r0 = [r for r in rows if r[0] == K and r[1] == 0][0]
            r1 = [r for r in rows if r[0] == K and r[1] == 1][0]
            print('     K=%-9g main %d at log kappa %s | image %d at log kappa %s' % (K, r0[2], r0[3], r1[2], r1[3]))


if __name__ == '__main__':
    main()
