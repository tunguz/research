"""Figure of the small-K limit picture (floating point data). Run: python sk_figure.py SCRATCH OUT.png"""
import math
import pathlib
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from sk_cross import crossings  # noqa: E402
import sk_lines_analyze as LA  # noqa: E402

NU = (math.sqrt(5) - 1)/2
S = pathlib.Path(sys.argv[1]); OUT = sys.argv[2]
CEN = S/'run'/'census'
OLD = pathlib.Path(sys.argv[3]) if len(sys.argv) > 3 else None
cols = {1e-3: '#1b9e77', 1e-6: '#d95f02', 1e-9: '#7570b3', 1e-12: '#e7298a'}


def census(K):
    f = CEN/('K%.8g.npz' % K)
    if not f.exists() and OLD is not None:
        f = OLD/('K%.8g.npz' % K)
    return f


fig, ax = plt.subplots(2, 4, figsize=(22, 10.5))
# (a) rescaled plane
a = ax[0, 0]
for K, col in cols.items():
    f = census(K)
    if not f.exists():
        continue
    z = dict(np.load(f)); L = math.log(1/K)
    e = np.stack([np.cos(z['theta']), np.sin(z['theta'])], 1)
    st = z['c'][None, :] + z['rho_s'][:, None]*e
    a.plot(np.r_[st[:, 0], st[0, 0]]/L, np.r_[st[:, 1], st[0, 1]]/L, '-', color=col, lw=1.2, label='K=%.0e stable curve' % K)
    _, c, R = crossings(str(f), nmax=2)
    for n, ls in ((0, ':'), (1, '--')):
        r = R[R[:, 0] == n]; r = r[np.argsort(r[:, 2])]
        a.plot(r[:, 4]/L, r[:, 5]/L, ls, color=col, lw=0.8)
    a.plot(c[0]/L, c[1]/L, 'o', color=col, ms=4)
a.plot([0, 0, -1, 0], [0, -1, 0, 0], 'k-', lw=0.6, alpha=0.5)
a.plot(-1/3, -1/3, 'k+', ms=10)
a.set_xlabel('log g / log(1/K)'); a.set_ylabel('log p / log(1/K)')
a.set_title('(a) rescaled axis plane: stable curve (solid), orders 0 (dotted), 1 (dashed)\nconverge to the triangle g=1, p=O(1), D=O(1); dots c(K)')
a.legend(fontsize=7, loc='lower left'); a.set_aspect('equal')
# (b,c,d) corner charts from the line censuses
for k, (chart, xl, yl, title) in enumerate((('V1', 'log p', 'log D', '(b) corner V1 (face g = 0): A_dbl (square)'),
                                            ('V3', 'log g', 'log p', '(c) corner V3 (face D = 0)'),
                                            ('V2', 'log g', 'log D', '(d) corner V2 (face p = 0)'))):
    a = ax[0, 1 + k] if k < 3 else None
    for K, col in ((1e-6, cols[1e-6]), (1e-9, cols[1e-9]), (1e-12, cols[1e-12])):
        f = S/'lines'/('lines_%s_K%.3g.npz' % (chart, K))
        if not f.exists():
            continue
        z = dict(np.load(f)); th = float(z['theta']); e = np.array([math.cos(th), math.sin(th)])
        for n, ls in ((0, ':'), (1, '--'), (2, '-.'), (4, '-')):
            pts = []
            for i in range(len(z['kappa'])):
                if not z['ok'][i]:
                    continue
                d = z['dist'][i]; o = z['out'][i]; rs = z['rho_s'][i]
                g = (~np.isnan(d)) & (o[:, 1] == 2) & (d >= 1e-11*rs)
                It = o[g, 3]; rho = rs - d[g]
                s = np.sign(It - (n + 1)); ch = np.where(s[1:]*s[:-1] < 0)[0]
                for kk in ch[:1]:
                    w = (n + 1 - It[kk])/(It[kk + 1] - It[kk]); r = rho[kk] + w*(rho[kk + 1] - rho[kk])
                    A = z['start'][i] + r*e; lD = math.log(K/2) - A[0] - A[1]
                    pts.append({'V1': (A[1], lD), 'V2': (A[0], lD), 'V3': (A[0], A[1])}[chart])
            pts = np.array(pts)
            if len(pts):
                a.plot(pts[:, 0], pts[:, 1], ls, color=col, lw=1.0, label=('K=%.0e' % K) if n == 1 else None)
        # stable curve
        A = z['start'] + z['rho_s'][:, None]*e[None, :]
        lD = math.log(K/2) - A[:, 0] - A[:, 1]
        P = {'V1': (A[:, 1], lD), 'V2': (A[:, 0], lD), 'V3': (A[:, 0], A[:, 1])}[chart]
        a.plot(P[0], P[1], '-', color=col, lw=0.4, alpha=0.6)
    if chart == 'V1':
        a.plot(math.log(0.25), math.log(0.5), 'ks', ms=6, mfc='none')
        for kv in (-2, 0, math.log(2), 2, 4):
            xs = np.linspace(-6, 1.5, 2); a.plot(xs, xs + kv, color='0.75', lw=0.6)
        a.set_xlim(-6, 1.5); a.set_ylim(-4.5, 1.0)
    elif chart == 'V3':
        for kv in (-2, 0, 2):
            xs = np.linspace(-6, 0.1, 2); a.plot(xs, xs + kv, color='0.75', lw=0.6)
        a.set_xlim(-6, 0.1); a.set_ylim(-5, 1.5)
    else:
        for kv in (-2, 0, 2):
            xs = np.linspace(-6, 0.1, 2); a.plot(xs, xs - kv, color='0.75', lw=0.6)
        a.set_xlim(-6, 0.1); a.set_ylim(-5, 1.0)
    a.set_xlabel(xl); a.set_ylabel(yl)
    a.set_title(title + '\norders 0 (dotted), 1 (dashed), 2 (dash-dot), 4 (solid), thin: stable curve;\ngrey: limiting rays (constant ratio)', fontsize=9)
    a.legend(fontsize=7)
# (e) type-0 edge: Lambda vs rho
a = ax[1, 0]
for K in (1e-6, 1e-9, 1e-12):
    f = census(K)
    _, c, R = crossings(str(f), nmax=4)
    for n, mk in ((0, 'o'), (1, 's'), (2, '^'), (3, 'v')):
        r = R[R[:, 0] == n]
        g, p, D = np.exp(r[:, 4]), np.exp(r[:, 5]), np.exp(r[:, 6])
        eps = np.sqrt(2*g)*(p + D); rho = (D - p)/(D + p)
        sel = (r[:, 4] > r[:, 5]) & (r[:, 4] > r[:, 6]) & (eps < 0.2)
        a.plot(rho[sel], ((1 - g)/eps**NU)[sel], mk, color=cols[K], ms=3, label=('K=%.0e' % K) if n == 0 else None)
a.set_xlabel('rho = (D-p)/(D+p)'); a.set_ylabel('(1-g)/eps^nu')
a.set_title('(e) edge g -> 1 (type 0): (1-g)/eps^nu -> lambda_n, flat in rho\norders 0 (o), 1 (s), 2 (^), 3 (v)', fontsize=9)
a.legend(fontsize=7)
# (f,g) the four-crossing line
fl = np.load(S/'fourline.npy', allow_pickle=True).item()
for idx, K in enumerate((1e-9, 1e-12)):
    a = ax[1, 1 + idx]
    n = 1
    d = fl[(K, n)]; lmb = d['lmb']; s = d['s']; c = d['c']
    _, cc, R = crossings(str(census(K)), nmax=4)
    for m, col in ((0, '0.6'), (1, 'k'), (2, '0.4'), (3, '0.6')):
        r = R[R[:, 0] == m]
        g, p = np.exp(r[:, 4]), np.exp(r[:, 5])
        X = (1 - g)/s; Z = math.sqrt(2)*p/math.sqrt(K)
        sel = (X < 12) & (Z < 40) & (Z > 0.05)
        o = np.argsort(Z[sel])
        a.plot(Z[sel][o], X[sel][o], '.-', color=col, ms=2, lw=0.8 if m != 1 else 1.4, label='order %d (census rays)' % m)
    zz = np.logspace(-1.3, math.log10(40), 300)
    a.plot(zz, (zz + 1/zz)**NU, 'r-', lw=0.8, label='limit (Z+1/Z)^nu')
    a.plot(zz, 1.5 + zz/4, 'b-', lw=1.0, label='line X = 3/2 + Z/4')
    rows = d['rows']
    for rw in rows[:3]:
        # the ray from c(K) through the crossing, drawn in the (Z, X) chart
        th = rw[4]; e = np.array([math.cos(th), math.sin(th)])
        A0 = np.array([rw[0], rw[1]]); R0 = np.hypot(*(A0 - c))
        rr = np.linspace(R0 - 40*s, R0 + 0.5*s, 200)
        B = c[None, :] + rr[:, None]*e[None, :]
        ok = B[:, 0] < 0
        Xr = (1 - np.exp(B[ok, 0]))/s; Zr = math.sqrt(2)*np.exp(B[ok, 1])/math.sqrt(K)
        a.plot(Zr, Xr, 'g-', lw=1.5)
        a.plot(rw[3], rw[2], 'go', ms=6, mfc='none')
    a.set_xscale('log'); a.set_xlim(0.05, 40); a.set_ylim(0, 12)
    a.set_xlabel('Z = sqrt(2) p / sqrt(K)'); a.set_ylabel('X = (1-g)/(lambda_1 K^(nu/2))')
    a.set_title('(%s) K=%.0e, order 1 near g = 1 in the chart of experiment.md:\nthe line (blue) meets it 3 times; rays from c(K) (green) are Z = const' % ('fg'[idx], K), fontsize=9)
    a.legend(fontsize=6, loc='upper left')
# (h) the axis plane at K = 1e-9 with the line and the rays
a = ax[1, 3]
K = 1e-9; d = fl[(K, 1)]; c = d['c']
z = dict(np.load(census(K))); e = np.stack([np.cos(z['theta']), np.sin(z['theta'])], 1)
st = z['c'][None, :] + z['rho_s'][:, None]*e
a.plot(np.r_[st[:, 0], st[0, 0]], np.r_[st[:, 1], st[0, 1]], 'k-', lw=0.6, label='stable curve')
_, cc, R = crossings(str(census(K)), nmax=2)
r = R[R[:, 0] == 1]; r = r[np.argsort(r[:, 2])]
a.plot(np.r_[r[:, 4], r[0, 4]], np.r_[r[:, 5], r[0, 5]], 'k--', lw=1.0, label='order 1')
fin = np.isfinite(d['It']) | True
a.plot(d['lg'], d['lp'], 'b-', lw=1.2, label='(g,p)-line of experiment.md')
for rw in d['rows']:
    a.plot([c[0], rw[0] + 0.3*(rw[0] - c[0])/np.hypot(rw[0] - c[0], rw[1] - c[1])],
           [c[1], rw[1] + 0.3*(rw[1] - c[1])/np.hypot(rw[0] - c[0], rw[1] - c[1])], 'g-', lw=0.8)
    a.plot(rw[0], rw[1], 'go', ms=5, mfc='none')
a.plot(c[0], c[1], 'k+', ms=10)
a.set_xlim(-22, 0.5); a.set_ylim(-22, 2)
a.set_xlabel('log g'); a.set_ylabel('log p')
a.set_title('(h) K=1e-9: the line is a curve in the axis plane; its four\ncrossings with order 1 lie on four different rays from c(K) (green)', fontsize=9)
a.legend(fontsize=7, loc='lower left')
fig.tight_layout()
fig.savefig(OUT, dpi=80)
print('wrote', OUT)
