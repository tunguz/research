"""Figure: coverage of the component census (left) and the tongue at the double end (right). Floating point.

Run:  python cx_figure.py SCRATCH K_tongue out.png
"""
import glob
import math
import pathlib
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_components as CC  # noqa: E402


def main():
    scratch = pathlib.Path(sys.argv[1])
    Kt = sys.argv[2]
    fig, axs = plt.subplots(1, 2, figsize=(15, 6))
    ax = axs[0]
    for sub, col, lab in (('census', 'C0', 'full circle, 360 rays'), ('census1440', 'C2', 'full circle, 1440 rays'),
                          ('sector', 'C3', 'sector at the double end, 600 rays')):
        files = sorted(glob.glob(str(scratch/sub/'K*.npz')), key=lambda f: float(pathlib.Path(f).stem[1:]))
        first = True
        for f in files:
            K, nr, nb, per, miss, res = CC.analyze(f)
            if not res:
                continue
            Ls = [r['L'] for r in res]
            good = [r['L'] for r in res if not [q for q in r['islands'] if not q['touches_edge']]]
            off = {'census': 0, 'census1440': 0.03, 'sector': -0.03}[sub]
            x = K*(1 + off)
            ax.plot([x, x], [min(good) - 1, max(good) - 1], '-', color=col, lw=2 if sub == 'census' else 1.2,
                    label=lab if first else None)
            first = False
    ax.set_xscale('log')
    ax.set_xlabel('K')
    ax.set_ylabel('order n (single component at the grid resolution)')
    ax.axhline(4, color='k', lw=0.5, ls=':')
    ax.legend(loc='upper left')
    ax.set_title('Orders whose fixed-K set is one closed curve, per level')
    # tongue
    z = np.load(scratch/'sector'/('K%s.npz' % Kt))
    out, dist, rho_s, th = z['out'], z['dist'], z['rho_s'], z['theta']
    It = np.where(out[:, :, 1] == 2, out[:, :, 3], np.nan)
    u = -np.log10(dist/rho_s[:, None])
    ax = axs[1]
    T = np.repeat(th[:, None], It.shape[1], 1)
    sc = ax.scatter(T.ravel(), u.ravel(), c=np.clip(It, 0, 16).ravel(), s=1.5, cmap='turbo')
    plt.colorbar(sc, ax=ax, label='It')
    for i in range(len(th)):
        v = It[i]
        g = ~np.isnan(v)
        for n in range(1, 30):
            w = v[g] - n
            s = np.sign(w)
            for k in np.where(s[1:]*s[:-1] < 0)[0]:
                a = w[k]/(w[k] - w[k + 1])
                ax.plot(th[i], u[i][g][k] + a*(u[i][g][k + 1] - u[i][g][k]), 'k.', ms=0.6)
    ax.set_xlabel('ray angle theta about c(K)')
    ax.set_ylabel('u = -log10(distance to the stable curve / rho_s)')
    ax.set_title('K = %s near the double end: integer levels (black) and It' % Kt)
    ax.set_ylim(0.8, 8)
    plt.tight_layout()
    plt.savefig(sys.argv[3], dpi=90)


if __name__ == '__main__':
    main()
