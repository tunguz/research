"""Radial phase study: figure. FLOATING POINT data from rp_rays.py and rp_centre.py.

Panels:
  (a) minimum normalized margin eta against gamma(K): all levels above the lowest order present (centre c),
      integer crossings only, the same from the minimiser c* of Theta;
  (b) the gradient of Theta at c(K) across the affine locus, and the dip depth, against K, with the resonances K_n;
  (c)-(f) where the margin is thinnest: samples in the scaled plane coloured by log10 eta, at four levels;
      grey: dTheta/dr <= 0 (the dip below Theta_c); star: the minimum of eta over levels >= N + 1.

Run:  python3 rp_figure.py SCRATCH OUT
"""
import glob
import math
import pathlib
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt   # noqa: E402
import numpy as np                # noqa: E402

SCRATCH = pathlib.Path(sys.argv[1])
OUT = pathlib.Path(sys.argv[2])
KSTAR = 32/729


def eta_ray(rw, Tc):
    ok = (rw[:, 11] == -1) & (rw[:, 12] == 1) & np.isfinite(rw[:, 2]) & (rw[:, 4] <= 0.2*np.abs(rw[:, 3]))
    r, th, D = rw[:, 1], rw[:, 2], rw[:, 3]
    eta = np.full(len(rw), np.nan)
    if ok.sum() < 3:
        return eta
    rr, tt = r[ok], th[ok]
    kmin = int(math.floor(Tc)) + 1
    cross = {}
    for k in range(kmin, int(math.floor(np.nanmax(tt))) + 2):
        s = np.where((tt[:-1] < k) & (tt[1:] >= k))[0]
        if len(s):
            i = s[0]
            cross[k] = rr[i] + (k - tt[i])/(tt[i + 1] - tt[i])*(rr[i + 1] - rr[i])
    for i in np.where(ok)[0]:
        if th[i] <= Tc:
            continue
        k = int(math.floor(th[i]))
        lo = 0.0 if k < kmin else cross.get(k, np.nan)
        hi = cross.get(k + 1, np.nan)
        if np.isfinite(lo) and np.isfinite(hi) and hi > lo:
            eta[i] = D[i]*(hi - lo)
    return eta


def level(fn, centre):
    d = np.load(fn, allow_pickle=True)
    Tc = float(d['Tc']) if centre == 'c' else float(d['Ts'])
    N1 = math.floor(Tc) + 1
    pts = []
    for i in range(len(d['ang'])):
        rw = d['rows'][i]
        rw = rw[np.isfinite(rw[:, 0])]
        eta = eta_ray(rw, Tc)
        e = np.array([math.cos(d['ang'][i]), math.sin(d['ang'][i])])
        for k in range(len(rw)):
            X = d['Xcen'] + rw[k, 1]*e
            pts.append((X[0], X[1], eta[k], rw[k, 2], rw[k, 3], rw[k, 0]))
    P = np.array(pts)
    sel = np.isfinite(P[:, 2]) & (P[:, 3] >= N1)
    emin_N1 = np.nanmin(P[sel, 2]) if sel.any() else np.nan
    ints = d['ints']
    good = ints[:, 5] <= 0.2*np.abs(ints[:, 4]) if len(ints) else np.zeros(0, bool)
    emin_int = np.nan
    if good.any():
        q = ints[good]
        etas = []
        for i in np.unique(q[:, 0]).astype(int):
            z = q[q[:, 0] == i]
            z = z[np.argsort(z[:, 1])]
            for k in range(1, len(z) - 1):
                if z[k - 1, 1] == z[k, 1] - 1 and z[k + 1, 1] == z[k, 1] + 1:
                    etas.append(z[k, 4]*(z[k + 1, 2] - z[k - 1, 2])/2)
        if etas:
            emin_int = min(etas)
    return dict(K=float(d['K']), gam=float(d['gam']), P=P, emin_N1=emin_N1, emin_int=emin_int, d=d, Tc=Tc, N1=N1)


def main():
    files_c = sorted(glob.glob(str(SCRATCH / 'data' / 'rays_K*_c_f0.50.npz')),
                     key=lambda s: float(s.split('_K')[1].split('_')[0]))
    files_s = sorted(glob.glob(str(SCRATCH / 'data' / 'rays_K*_cstar_f0.50.npz')),
                     key=lambda s: float(s.split('_K')[1].split('_')[0]))
    files_6 = sorted(glob.glob(str(SCRATCH / 'data' / 'rays_K*_c_f0.60.npz')),
                     key=lambda s: float(s.split('_K')[1].split('_')[0]))
    Lc = [level(f, 'c') for f in files_c]
    Ls = [level(f, 'cstar') for f in files_s]
    L6 = [level(f, 'c') for f in files_6]
    fig = plt.figure(figsize=(15, 9.5))
    ax = fig.add_subplot(2, 3, 1)
    Ks = [x['K'] for x in Lc]
    xi = {round(k, 12): i for i, k in enumerate(Ks)}
    def xs(LL):
        return [xi.get(round(x['K'], 12), np.nan) for x in LL]
    for LL, lab, mk in [(Lc, 'centre c, f=1/2, levels >= N+1', 'o-'), (Ls, 'centre c*, f=1/2, levels >= N+1', 's--'),
                        (L6, 'centre c, f=0.6, levels >= N+1', '^:')]:
        if LL:
            e = np.array([x['emin_N1'] for x in LL])
            ax.plot(xs(LL), np.where(e > 0, e, np.nan), mk, ms=4, label=lab)
            neg = [(xx, 1.5e-3) for xx, x in zip(xs(LL), LL) if not (x['emin_N1'] > 0)]
            if neg:
                ax.plot(*zip(*neg), 'x', color=ax.lines[-1].get_color(), ms=9, mew=2)
    if Lc:
        ax.plot(xs(Lc), [x['emin_int'] if x['emin_int'] > 0 else np.nan for x in Lc], 'k.-', lw=0.8,
                label='centre c, f=1/2, integer crossings')
    ax.set_yscale('log')
    ax.set_ylim(1e-3, 2)
    ax.set_xticks(range(len(Ks)))
    labs = []
    for k in Ks:
        lo_, hi_ = 1/3, 0.5
        for _ in range(100):
            mm = 0.5*(lo_ + hi_)
            if 8*mm**3*(1 - mm)**2*(1 - 2*mm) > k:
                lo_ = mm
            else:
                hi_ = mm
        g = math.sqrt(3*lo_ - 1)
        labs.append('%.4g' % k if k < 0.0437 else 'gam %.2f' % g)
    ax.set_xticklabels(labs, rotation=90, fontsize=7)
    ax.set_xlabel('level K (grid index)')
    ax.set_ylabel('min normalized margin eta')
    ax.set_title('(a) thinnest margin per level (x: a decrease)', fontsize=10)
    ax.legend(fontsize=7)
    # (b) centre gradient
    ax = fig.add_subplot(2, 3, 2)
    cf = OUT / 'rp_centre_f0.50.txt'
    if cf.exists():
        A = np.loadtxt(cf, comments='#', usecols=range(11))
        ax.plot(A[:, 0], A[:, 4], 'b-', lw=1, label='dTheta/d(across affine) at c')
        ax.plot(A[:, 0], A[:, 6], 'r-', lw=1, label='dip depth 0.5 g.H^-1.g')
        for n in range(0, 7):
            l = n + 3
            b = 10/(3*l*(l + 1) - 8)
            m = (1 - b)/3
            Kn = 8*m**3*(1 - m)**2*(1 - 2*m)
            ax.axvline(Kn, color='g' if n % 2 == 0 else 'm', lw=0.6, ls=':')
        ax.set_xlim(0.025, KSTAR)
        ax.axhline(0, color='k', lw=0.5)
        ax.set_xlabel('K (dotted: K_n, green even, magenta odd)')
        ax.set_title('(b) gradient of Theta at c(K) and dip depth')
        ax.legend(fontsize=7)
    # (c)-(f) maps
    picks = [1e-4, 0.02, 0.0436, 0.043879210867]
    for p, Kp in enumerate(picks):
        ax = fig.add_subplot(2, 3, 3 + p)
        x = min(Lc, key=lambda z: abs(z['K'] - Kp)) if Lc else None
        if x is None:
            continue
        P = x['P']
        neg = P[:, 4] <= 0
        sel = np.isfinite(P[:, 2]) & (P[:, 2] > 0)
        sc = ax.scatter(P[sel, 1], P[sel, 0], c=np.log10(P[sel, 2]), s=1.2, cmap='viridis', vmin=-2, vmax=1)
        ax.scatter(P[neg, 1], P[neg, 0], c='0.6', s=1.5)
        m2 = sel & (P[:, 3] >= x['N1'])
        if m2.any():
            j = np.argmin(np.where(m2, P[:, 2], np.inf))
            ax.plot(P[j, 1], P[j, 0], '*', color='r', ms=14, mec='k')
        d = x['d']
        ax.plot(d['Xc'][1], d['Xc'][0], 'k+', ms=10)
        ax.plot(d['Xs'][1], d['Xs'][0], 'kx', ms=8)
        ax.plot(d['Xdbl'][1], d['Xdbl'][0], 'rs', ms=5)
        ax.plot(0, 0, 'ro', ms=5)
        ax.set_xlabel('nu (scaled)')
        ax.set_ylabel('mu (scaled)')
        ax.set_title('(%s) K=%.6g: log10 eta, min %.2g' % ('cdef'[p], x['K'], x['emin_N1']), fontsize=9)
        plt.colorbar(sc, ax=ax, fraction=0.04)
    fig.tight_layout()
    fig.savefig(OUT / 'figure_radial_phase.png', dpi=110)
    print('wrote', OUT / 'figure_radial_phase.png')


if __name__ == '__main__':
    main()
