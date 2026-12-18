"""Figure for the Maslov study (FLOATING POINT data from ms_surface.py; static PNG).

(a): fixed-K order-4 circle in the plane (log kappa, U_L) at K = 0.01, from the 360 census rays merged with the
600 hairpin-sector rays; kappa > 1 half and kappa < 1 half in two colours, extrema of log kappa marked.
(b): unwrapped tangent angle of that curve along the circle for orders 2-5 at K = 0.01 (U_L rescaled by a positive
constant for display): total turning 2 pi for even orders, 0 for odd orders, i.e. Maslov index -2 and 0.
(c): order 4, kappa > 1 halves in (log kappa, log ell) at several K, folds of the (kappa, V) chart marked.
(d): order 1 at K = 1e-4: the kappa > 1 half crosses itself; the crossing is a pair of distinct order-1 profiles
with equal (K, kappa, ell).

Run:  python ms_figure.py DATA_DIR SECTOR_DIR OUT.png
"""
import pathlib
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_E_D import main_half, seg_intersections  # noqa: E402
from ms_chart import surface_points, Dmat  # noqa: E402

BLUE, ORANGE, INK, INK2 = '#257de0', '#f47230', '#191919', '#666666'
RAMP = ['#84b9f3', '#519ced', '#257de0', '#1b64be', '#0f4a96']


def merged(d, s, Ks, n):
    zd = dict(np.load(d/('ms_K%s_n%d.npz' % (Ks, n)))); zs = dict(np.load(s/('ms_K%s_n%d.npz' % (Ks, n))))
    lo, hi = zs['th'].min(), zs['th'].max()
    keep = (zd['th'] < lo) | (zd['th'] > hi)
    th = np.concatenate([zd['th'][keep], zs['th']])
    lk = np.concatenate([zd['out'][keep, 16], zs['out'][:, 16]])
    A = np.concatenate([zd['A'][keep], zs['A']])
    o = np.argsort(th)
    return lk[o], 2*A[o, 0] + A[o, 1]


def style(ax, title, xl, yl):
    ax.set_title(title, color=INK, fontsize=10, loc='left')
    ax.set_xlabel(xl, color=INK2, fontsize=9); ax.set_ylabel(yl, color=INK2, fontsize=9)
    ax.tick_params(colors=INK2, labelsize=8)
    for sp in ax.spines.values():
        sp.set_color('#cccccc')
    ax.grid(color='#eeeeee', lw=0.6)


def circle_panel(ax, d, s, Ks, n, title):
    x, y = merged(d, s, Ks, n)
    pos = x > 0
    for mask, col, lab in ((pos, BLUE, 'slope ratio > 1'), (~pos, ORANGE, 'slope ratio < 1 (hairpin)')):
        xx = np.where(mask, x, np.nan); yy = np.where(mask, y, np.nan)
        ax.plot(np.append(xx, xx[0]), np.append(yy, yy[0]), color=col, lw=1.5, label=lab)
    dx = np.diff(np.append(x, x[0]))
    ext = np.where(dx*np.roll(dx, -1) < 0)[0] + 1
    ext = ext % len(x)
    ax.plot(x[ext], y[ext], 'o', ms=5, mfc='white', mec=INK, mew=1.2, label='extremum of log kappa')
    style(ax, title, 'log kappa  (slope ratio k_R/k_L)', 'U_L = log(G^2 P) at the left axis')
    ax.legend(fontsize=7, frameon=False, loc='best')


def main():
    d, s, outp = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3]
    fig, axs = plt.subplots(2, 2, figsize=(11, 8.5), facecolor='white')
    circle_panel(axs[0, 0], d, s, '0.01', 4, '(a) order 4, K = 0.01: turning number +1, Maslov index -2')
    ax = axs[0, 1]
    for n, col in ((2, RAMP[0]), (3, '#f8a27a'), (4, BLUE), (5, ORANGE)):
        x, y = merged(d, s, '0.01', n)
        # scale y so that both coordinates vary by O(1) (a positive rescaling does not change the turning)
        y = y/np.ptp(y)*np.ptp(x)
        dx = np.diff(np.append(x, x[0])); dy = np.diff(np.append(y, y[0]))
        a = np.unwrap(np.arctan2(dy, dx))
        a = a - a[0]
        ax.plot(np.linspace(0, 1, len(a)), a/np.pi, color=col, lw=1.5,
                label='order %d: total %+.0f pi' % (n, (a[-1] + (((np.arctan2(dy[0], dx[0]) - np.arctan2(dy[-1], dx[-1]))
                                                                   + np.pi) % (2*np.pi) - np.pi))/np.pi))
    style(ax, '(b) K = 0.01: tangent angle of (log kappa, U_L) along the circle', 'position along the circle (ray order)',
          'unwrapped tangent angle / pi')
    ax.legend(fontsize=7, frameon=False, loc='best')
    ax = axs[1, 0]
    levels = ['0.001', '0.004', '0.01', '0.02', '0.0305']
    files = [d/('ms_K%s_n4.npz' % k) for k in levels]
    P = surface_points(files)
    D, W = Dmat(P, 'B', (0.0, 0.0, 0.0))
    for k, f, col in zip(levels, files, RAMP):
        z = dict(np.load(f)); H = main_half(z)
        ax.plot(H[:, 0], H[:, 1], color=col, lw=1.3, label='K = %s' % k)
        sel = np.where((P[:, 0] == float(z['K'])) & (P[:, 1] == 0))[0]
        o = sel[np.argsort(P[sel, 2])]
        sg = np.sign(D[o]); ch = np.where(sg[1:] != sg[:-1])[0]
        Hx = H[:, 0]
        for c in ch:
            lk = P[o[c], 13]
            j = int(np.argmin(np.abs(Hx - lk)))
            ax.plot(H[j, 0], H[j, 1], 'o', ms=5, mfc=INK, mec='white', mew=1.0,
                    label='fold of the (kappa, V) chart' if (k == levels[0] and c == ch[0]) else None)
    style(ax, '(c) order 4, slope ratio > 1: folds of the chart (slope ratio, length)', 'log kappa', 'log ell')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax = axs[1, 1]
    z = dict(np.load(d/'ms_K0.0001_n1.npz')); H = main_half(z)
    a, b = np.polyfit(H[:, 0], H[:, 1], 1)
    ax.plot(H[:, 0], H[:, 1] - a*H[:, 0] - b, color=BLUE, lw=1.5, label='order 1, K = 1e-4, slope ratio > 1')
    hits = [h for h in seg_intersections(H, H, True) if not (h[0] < 8 and h[1] > len(H) - 10)]
    for i, j, p in hits:
        ax.plot(p[0], p[1] - a*p[0] - b, 'o', ms=7, mfc='white', mec=INK, mew=1.4,
                label='two distinct profiles, same (K, kappa, ell)')
    style(ax, '(d) idea E fails: the curve (slope ratio, length) crosses itself', 'log kappa',
          'log ell - (%.3f log kappa + %.3f)' % (a, b))
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    fig.tight_layout()
    fig.savefig(outp, dpi=130)


if __name__ == '__main__':
    main()
