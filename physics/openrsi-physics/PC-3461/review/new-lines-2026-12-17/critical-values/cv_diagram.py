"""Assemble the critical-value diagram (table + figure) from the refinement, continuation and top runs.
FLOATING POINT.

Run: python cv_diagram.py DATA OUTDIR
Writes OUTDIR/critical_values.csv (one row per converged critical point or branch point) and
OUTDIR/figure_critical_values.png.
"""
import csv
import glob
import math
import pathlib
import sys

import numpy as np

DATA = pathlib.Path(sys.argv[1])
OUT = pathlib.Path(sys.argv[2])
KSTAR = 32/729
COL = {'th50': '#257de0', 'th60': '#f47230', 'it': '#00b894'}
NAME = {'th50': 'Θ, f = ½', 'th60': 'Θ, f = 0.6', 'it': 'It'}


def Kres(n):
    l = n + 3
    b = 10/(3*l*(l + 1) - 8)
    m = (1 - b)/3
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def rows():
    R = []
    # Newton-refined grid points
    for ph, f in (('th50', 'refined_th50.npy'), ('th60', 'refined_th60.npy'), ('it', 'refined_it.npy'),
                  ('it', 'refined_it1440.npy')):
        for r in np.load(DATA/f, allow_pickle=True):
            if r['status'] == 'converged':
                R.append((ph, r['K'], r['type'], r['T'], r['rel_depth'], 'grid+Newton'))
    for r in np.load(DATA/'refined_sector.npy', allow_pickle=True):
        if r['status'] == 'converged':
            R.append(('it', r['K'], r['type'], r['T'], r['rel_depth'], 'grid+Newton (A_dbl sector)'))
    if (DATA/'gn_out.npy').exists():
        for r in np.load(DATA/'gn_out.npy', allow_pickle=True):
            if r['newton'] == 'converged':
                R.append((r['phase'], r['K'], r['newton_type'], r['newton_T'], np.nan, 'grid+gradient-min+Newton'))
    for fn in glob.glob(str(DATA/'polar'/'*.npz')):
        d = dict(np.load(fn, allow_pickle=True))
        for r in d['refined']:
            if r['status'] == 'converged':
                R.append((str(d['phase']), float(d['K']), r['type'], r['T'], r['rel_depth'], 'grid+Newton'))
    # basin minimum at the top levels where Newton stops at the precision floor (value is still accurate)
    for ph, f in (('th50', 'refined_th50.npy'), ('th60', 'refined_th60.npy')):
        for r in np.load(DATA/f, allow_pickle=True):
            if r['status'] == 'maxit' and r['K'] > 0.0438 and r.get('gn', 1) < 1e-4:
                R.append((ph, r['K'], 'min', r['T'], r['rel_depth'], 'grid+Newton (gn<1e-4)'))
    # continuation
    for f in glob.glob(str(DATA/'follow*.npy')):
        for r in np.load(f, allow_pickle=True):
            if not r['ok']:
                continue
            for t in r['branch']:
                R.append((r['phase'], t[0], r['type'], t[1], t[4], 'continuation'))
    # tangency points at the tops
    for f in ('tops.npy', 'tops2.npy'):
        p = DATA/f
        if p.exists():
            for r in np.load(p, allow_pickle=True):
                R.append((r['phase'], r['Kstar'], 'min', r['T'], 1.0, 'top n=%d' % r['n']))
    return R


def main():
    R = rows()
    # de-duplicate (phase, K, type, value rounded)
    seen = set()
    U = []
    for r in sorted(R, key=lambda r: (r[0], r[1], r[3])):
        key = (r[0], '%.8g' % r[1], r[2], round(r[3], 6))
        if key in seen:
            continue
        seen.add(key)
        U.append(r)
    with open(OUT/'critical_values.csv', 'w', newline='') as fh:
        w = csv.writer(fh)
        w.writerow(['phase', 'K', 'type', 'value', 'depth_over_R', 'source'])
        for r in U:
            w.writerow([r[0], '%.12g' % r[1], r[2], '%.9f' % r[3], '%.3e' % r[4], r[5]])
    # nearest-integer distance of every non-top critical point
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size': 9, 'axes.edgecolor': '#999999', 'axes.labelcolor': '#191919',
                         'xtick.color': '#666666', 'ytick.color': '#666666'})
    fig, axs = plt.subplots(1, 2, figsize=(11, 4.6))
    # panel (a): all critical values against log10 K (K <= 0.03): grid+Newton points as dots, continued
    # branches as lines (minima solid, saddles dashed)
    ax = axs[0]
    for v, lab in ((1, 'level 1 (order 0)'), (2, 'level 2 (order 1)')):
        ax.axhline(v, color='#bbbbbb', lw=0.8, zorder=0)
        ax.text(-8.95, v + 0.03, lab, color='#666666', fontsize=7)
    for ph in ('th50', 'th60', 'it'):
        pts = np.array([(r[1], r[3]) for r in U if r[0] == ph and r[5].startswith('grid') and r[1] <= 0.03])
        if len(pts):
            ax.plot(np.log10(pts[:, 0]), pts[:, 1], 'o', ms=3, mfc='none', mew=0.8, color=COL[ph],
                    label='%s: grid + Newton' % NAME[ph])
    for f in sorted(glob.glob(str(DATA/'follow*.npy'))):
        for r in np.load(f, allow_pickle=True):
            if not r['ok'] or len(r['branch']) < 20:
                continue
            br = np.array([t[:2] for t in r['branch']])
            ax.plot(np.log10(br[:, 0]), br[:, 1], '-' if r['type'] == 'min' else '--', lw=1.2, color=COL[r['phase']])
    sl = np.array([(r[1], r[3]) for r in U if r[0] == 'it' and r[2] == 'saddle' and 1.5 < r[3] < 1.8])
    ax.plot([], [], 'k-', lw=1.2, label='continued minimum branch')
    ax.plot([], [], 'k--', lw=1.2, label='continued saddle branch')
    ax.text(-8.9, 1.70, 'It: saddle in the G ≥ 1 sliver (K = 1e-5, 1e-4, 1e-3)', fontsize=7, color='#444444')
    ax.text(-8.9, 2.36, 'It: min/saddle pair, ends at K ≈ 1.07e-3', fontsize=7, color='#444444')
    ax.text(-8.9, 2.06 + 0.0, '', fontsize=7)
    ax.text(-6.5, 2.05, 'Θ, f = ½: pair, ends at K ≈ 1.14e-3', fontsize=7, color='#444444')
    ax.text(-8.9, 0.66, 'It: second min/saddle pair, ends at K = 1.43e-4', fontsize=7, color='#444444')
    ax.text(-6.0, 0.20, 'basin minima', fontsize=7, color='#444444')
    ax.set_xlim(-9.2, math.log10(0.03) + 0.1)
    ax.set_xlabel('log₁₀ K')
    ax.set_ylabel('critical value of the phase at fixed K')
    ax.set_ylim(-0.05, 2.6)
    ax.set_title('(a) every critical point found, 10⁻⁹ ≤ K ≤ 0.03', fontsize=9, loc='left')
    ax.legend(fontsize=7, frameon=False, loc='center left', bbox_to_anchor=(0.52, 0.52))
    # panel (b): the basin minimum near the top against K_* - K
    ax = axs[1]
    for ph in ('th50', 'th60', 'it'):
        pts = np.array([(r[1], r[3]) for r in U if r[0] == ph and r[2] == 'min' and r[4] > 0.5
                        and r[1] > 0.02 and not r[5].startswith('top')])
        o = np.argsort(pts[:, 0])
        ax.plot(np.log10(KSTAR - pts[o, 0]), pts[o, 1], '-o', ms=2.5, lw=1.2, color=COL[ph], label=NAME[ph])
    tops = [r for r in U if r[5].startswith('top')]
    ax.plot([math.log10(KSTAR - r[1]) for r in tops], [r[3] for r in tops], 's', ms=5, mfc='none', mec='#191919',
            mew=0.8, label='min = n + 1 at K_n (even n) / M_n (odd n)')
    for v in range(0, 30):
        ax.axhline(v, color='#e5e5e5', lw=0.6, zorder=0)
    ax.invert_xaxis()
    ax.set_xlabel('log₁₀ (K_* − K)')
    ax.set_ylabel('basin minimum of the phase')
    ax.set_title('(b) basin minimum near the top; integer crossings only at the tops', fontsize=9, loc='left')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    fig.tight_layout()
    fig.savefig(OUT/'figure_critical_values.png', dpi=150)
    print('rows', len(U))


if __name__ == '__main__':
    main()
