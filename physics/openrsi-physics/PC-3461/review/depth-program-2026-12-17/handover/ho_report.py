"""Hand-over map, pass 3: gap lists for several hand-over depths and collar criteria, and the figure.

Reads ROWS = the ho_rows.npy written by ho_analysis.py, the limiting curves written by ho_limit.py
(LIMDIR/ho_limit_curves.npy) and, optionally, the Experiment-1-rule decision tables (EXP1DIR/dec_*.txt
from the original Experiment 1 pipeline re-run on the same grid). Floating point.

Writes OUT/ho_gaps.txt, OUT/ho_coverage.csv and OUT/figure_handover.png.

Run:  python3 ho_report.py ROWS LIMDIR OUT [EXP1_DECISION_FILE]
"""
import math
import pathlib
import sys

import numpy as np

import ho_analysis as H

CRIT = [('N0.5', 'normal tube, 1/2 radius of curvature (scaled)'),
        ('N0.8', 'normal tube, 0.8 radius of curvature (scaled)'),
        ('Nmed', 'normal tube, medial axis (exact injectivity)'),
        ('Rext', 'radial chart from the lower homogeneous data, extreme arcs'),
        ('Rall', 'radial chart, whole stable curve to A_dbl')]
EHS = [1e-2, 5e-3, 3e-3, 2e-3]


def exp1_rule(path):
    """n0 from an Experiment-1 decision table: {K: (n0_N, n0_tilde, n0_direct)}."""
    import re
    out = {}
    if not path or not pathlib.Path(path).exists():
        return out
    pat = re.compile(r'^(\S+)\s.*\s(\S+)\s+\[(\S+)\s*\]\s+(\S+)\s+(yes|no)\s*$')
    for line in pathlib.Path(path).read_text().splitlines():
        m = pat.match(line)
        if not m:
            continue
        try:
            K = float(m.group(1))
        except ValueError:
            continue
        iv = lambda x: int(x) if x.isdigit() else None
        out[K] = (iv(m.group(2)), iv(m.group(3)), iv(m.group(4)))
    return out


def gaps(rows, key, eh, nc_over=None):
    res = []
    for r in rows:
        K = r['K']
        nc = nc_over.get(K) if nc_over is not None else r['nc_' + key]
        if nc is None:
            continue                          # inconclusive level (nothing covered up to the deepest order)
        for n in range(4, nc):
            if K <= H.Kn(n) and H.eps_n(n, K) < eh:
                res.append((n, K))
    return res


def intervals(rows, gl):
    """Group gap points by order into K-intervals bounded by the neighbouring grid levels."""
    Ks = [r['K'] for r in rows]
    by = {}
    for n, K in gl:
        by.setdefault(n, []).append(K)
    out = {}
    for n, ks in sorted(by.items()):
        segs = []
        for K in sorted(ks):
            i = Ks.index(K)
            lo = Ks[i - 1] if i > 0 else K
            hi = Ks[i + 1] if i + 1 < len(Ks) else K
            if segs and segs[-1][1] >= lo:
                segs[-1][1] = hi
                segs[-1][2].append(K)
            else:
                segs.append([lo, hi, [K]])
        out[n] = segs
    return out


def main():
    rows = list(np.load(sys.argv[1], allow_pickle=True))
    limdir = pathlib.Path(sys.argv[2])
    out = pathlib.Path(sys.argv[3])
    e1 = exp1_rule(sys.argv[4] if len(sys.argv) > 4 else None)
    rows.sort(key=lambda r: r['K'])
    lines = ['# Gap lists (floating point): (n, K) with 4 <= n < n_c(K), eps_n(K) < eps_h, K <= K_n.',
             '# Levels where a criterion covers no order up to the deepest analysed one are skipped (inconclusive):',
             '# ' + ', '.join('%s at K=%s' % (k, ','.join('%.6g' % r['K'] for r in rows if r['nc_' + k] is None))
                             for k, _ in CRIT if any(r['nc_' + k] is None for r in rows))]
    crits = list(CRIT)
    gsum = {}
    nc_e1 = None
    if e1:
        nc_e1 = {K: v[0] for K, v in e1.items()}
        crits.append(('E1', 'Experiment 1 rule re-run (Euclidean tube in A, B-criterion in Phi_N)'))
    for key, name in crits:
        for eh in EHS:
            if key == 'E1':
                rr = [r for r in rows if r['K'] in nc_e1]
                gl = gaps(rr, key, eh, nc_e1)
            else:
                rr = rows
                gl = gaps(rows, key, eh)
            byK = {}
            for n, K in gl:
                byK.setdefault(K, []).append(n)
            if byK:
                gsum.setdefault(key, {})[eh] = '%d levels, K %.5g-%.5g, orders %d-%d' % (
                    len(byK), min(byK), max(byK), min(n for n, _ in gl), max(n for n, _ in gl))
            else:
                gsum.setdefault(key, {})[eh] = 'none'
            desc = '; '.join('K=%.6g: n=%d..%d' % (K, min(v), max(v)) for K, v in sorted(byK.items()))
            lines.append('%-5s eps_h=%.0e  %4d (n,K) points  %s' % (key, eh, len(gl), desc or 'none'))
    # per-order hand-over levels: K_c(n) = last grid level up to which n_c(K') <= n at every grid level K' <= K
    lines.append('')
    lines.append('# Per-order hand-over: K_c(n) = largest grid level K with n_c(K\') <= n for all grid levels K\' <= K')
    lines.append('# (the collar covers order n up to K_c(n), the true edge lies below the next grid level), versus')
    lines.append('# K_h(n) = start of the upper part at eps_h = 1e-2 (certified, ho_cert_windows.txt). GAP: the next grid level is still\n# below K_h(n), so the gap [edge, K_h(n)] is non-empty; edge?: K_h(n) lies between the two grid levels (undecided).')
    lines.append('# n   K_h(n)    ' + '  '.join('%-14s' % ('K_c ' + k) for k, _ in crits))
    for n in range(4, 17):
        kh = None
        for r in rows:
            pass
        lo, hi = 1/3 + 1e-12, 0.4999
        for _ in range(200):
            mm = 0.5*(lo + hi)
            g, o = math.sqrt(3*mm - 1), 0.5*math.sqrt(25 - 35*mm)
            if math.exp(-(n + 1)*math.pi*g/o) > 1e-2:
                lo = mm
            else:
                hi = mm
        kh = 8*lo**3*(1 - lo)**2*(1 - 2*lo)
        cells = []
        for key, _ in crits:
            src = [(r['K'], (nc_e1.get(r['K']) if key == 'E1' else r['nc_' + key])) for r in rows
                   if key != 'E1' or r['K'] in nc_e1]
            kc = None
            for K, nc in src:
                if nc is not None and nc <= n:
                    kc = K
                else:
                    break
            nxt = next((K for K, nc in src if kc is not None and K > kc), None)
            flag = ''
            if (kc or 0) < kh:
                flag = ' GAP' if (nxt is not None and nxt <= kh) else ' edge?'
            cells.append(('%.5g' % kc if kc else '-') + ('<%.5g' % nxt if nxt else '') + flag)
        lines.append('%2d  %.6f  ' % (n, kh) + '  '.join('%-14s' % c for c in cells))
    (out / 'ho_gaps.txt').write_text('\n'.join(lines) + '\n')
    gt = ['| %s | %s |' % (dict(crits)[k], ' | '.join(gsum[k][eh] for eh in EHS)) for k, _ in crits]
    (out / 'ho_gap_table.md').write_text('\n'.join(gt) + '\n')
    print('\n'.join(lines))
    # coverage csv
    cs = ['K,gamma,star,' + ','.join('nc_' + k for k, _ in CRIT) + ',n_h(1e-2),eps_at_nc_N0.5,eps_at_nc-1_N0.5']
    for r in rows:
        K = r['K']
        nh = next(n for n in range(0, 10000) if H.eps_n(n, K) < 1e-2)
        nc = r['nc_N0.5']
        cs.append('%.12g,%.5f,%d,%s,%d,%.3e,%.3e' % (K, r['gam'], r['star'], ','.join(str(r['nc_' + k]) for k, _ in CRIT),
                                                    nh, H.eps_n(nc, K) if nc else np.nan,
                                                    H.eps_n(nc - 1, K) if nc and nc > 1 else np.nan))
    (out / 'ho_coverage.csv').write_text('\n'.join(cs) + '\n')
    md = ['| K | gamma | N(K) | n_h(K), eps_h = 1e-2 | n_c E1 rule | n_c tube 0.5 | n_c tube 0.8 | n_c medial | n_c radial |',
          '|---|---|---|---|---|---|---|---|---|']
    for r in rows:
        K = r['K']
        N = next(n for n in range(0, 10**4) if K <= H.Kn(n))
        nh = next(n for n in range(0, 10**4) if H.eps_n(n, K) < 1e-2)
        e1v = e1.get(K, (None,))[0] if e1 else None
        cell = lambda nc: '-' if nc is None else ('**%d**' % nc if nc > max(nh, N, 4) else '%d' % nc)
        md.append('| %.7g | %.3f | %d | %d | %s | %s | %s | %s | %s |' % (
            K, r['gam'], N, nh, cell(e1v) if e1 and K in e1 else 'n/a', cell(r['nc_N0.5']), cell(r['nc_N0.8']),
            cell(r['nc_Nmed']), cell(r['nc_Rall'])))
    (out / 'ho_map_table.md').write_text('\n'.join(md) + '\n')
    figure(rows, limdir, out, e1)


def figure(rows, limdir, out, e1):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(1, 2, figsize=(14, 5.8), gridspec_kw=dict(width_ratios=[1.35, 1]))
    a = ax[0]
    gams = np.array([r['gam'] for r in rows])
    Kgrid = np.array([r['K'] for r in rows])
    # depth of each order as a function of gamma
    gg = np.linspace(0.04, 0.54, 400)
    for n in range(4, 80):
        e = []
        for g in gg:
            m = (1 + g*g)/3
            o = 0.5*math.sqrt(25 - 35*m)
            K = 8*m**3*(1 - m)**2*(1 - 2*m)
            e.append(math.exp(-(n + 1)*math.pi*g/o) if K <= H.Kn(n) else np.nan)
        a.plot(gg, e, '-', color='0.82', lw=0.6, zorder=1)
        if n <= 8:
            i = np.nanargmax(np.array(e) > 0)
            a.text(0.535, e[-1], str(n), fontsize=7, color='0.4', va='center')
    a.axhline(1e-2, color='k', ls='--', lw=1)
    a.text(0.05, 1.15e-2, 'eps_h = 1e-2', fontsize=8)
    marks = {'N0.5': ('v', 'tab:red'), 'N0.8': ('^', 'tab:orange'), 'Nmed': ('s', 'tab:purple'), 'Rall': ('o', 'tab:green')}
    for key, (mk, col) in marks.items():
        y = [H.eps_n(r['nc_' + key], r['K']) if r['nc_' + key] else np.nan for r in rows]
        y1 = [H.eps_n(r['nc_' + key] - 1, r['K']) if r['nc_' + key] and r['nc_' + key] > 1 else np.nan for r in rows]
        lab = dict(CRIT)[key]
        a.plot(gams, y, mk, color=col, ms=5, label='lowest covered order: ' + lab, zorder=3)
        a.plot(gams, y1, mk, color=col, ms=5, mfc='none', zorder=3)
    if e1:
        ks = sorted(e1)
        nc_e1g = {K: v[0] for K, v in e1.items()}
        y = [H.eps_n(e1[K][0], K) if e1[K][0] else np.nan for K in ks]
        a.plot([H.gam_om(K)[0] for K in ks], y, 'D', color='tab:blue', mec='k', ms=6, zorder=5,
               label='lowest covered order: Experiment-1 rule (re-run, K <= 0.0436)')
        ge = gaps([r for r in rows if r['K'] in nc_e1g], 'E1', 1e-2, nc_e1g)
        if ge:
            a.plot([H.gam_om(K)[0] for n, K in ge], [H.eps_n(n, K) for n, K in ge], 'o', mfc='none', mec='tab:blue',
                   ms=11, mew=1.5, zorder=6, label='gap (n, K) for the Experiment-1 rule, eps_h = 1e-2')
    # gaps for N0.5 at 1e-2
    gl = gaps(rows, 'N0.5', 1e-2)
    if gl:
        a.plot([H.gam_om(K)[0] for n, K in gl], [H.eps_n(n, K) for n, K in gl], 'x', color='k', ms=6,
               label='gap (n, K) for the 1/2-curvature tube (scaled), eps_h = 1e-2')
    for v, lab, col in ((2.364e-3, 'limit, tube 0.5', 'tab:red'), (3.755e-3, 'limit, tube 0.8', 'tab:orange'),
                        (4.670e-3, 'limit, focal', 'tab:purple')):
        a.plot([0.035, 0.0], [v, v], '-', color=col, lw=2.5, alpha=0.7)
    a.text(0.034, 1.8e-3, 'bars at gamma -> 0: limits of\nthe normal-tube reach (f = 0.5,\n0.8, 1; certified in the limit model)', fontsize=6, va='top')
    a.set_yscale('log')
    a.set_ylim(1e-6, 0.3)
    a.set_xlim(0.545, 0.0)
    a.set_xlabel('gamma = sqrt(3m-1)   (K = 0.030 at 0.53, K = 0.040 at 0.39, K -> K_* as gamma -> 0)')
    a.set_ylabel('depth eps_n(K) = exp(-(n+1) pi gamma/omega)')
    a.set_title('Collar coverage at each level (filled: lowest covered order; open: first uncovered)', fontsize=9)
    a.legend(fontsize=6.5, loc='lower left', framealpha=0.9)
    # corner panel
    b = ax[1]
    cur = np.load(limdir / 'ho_limit_curves.npy', allow_pickle=True)
    C0 = math.sqrt(30)/math.pi
    mu = np.linspace(-7.5, 0, 400)
    nu = np.sqrt(np.maximum(-mu*np.sqrt(np.maximum(1 + 2*mu/15, 0)), 0)/C0)
    b.plot(mu, nu, 'k-', lw=2, label='oval (2) of NEAR_EXTREMAL (limit of the stable curve)')
    b.plot(mu, -nu, 'k-', lw=2)
    cmap = plt.get_cmap('viridis')
    for i, (t, om, C) in enumerate(cur):
        b.plot(C[:, 0], C[:, 1], '-', lw=1, color=cmap(i/len(cur)),
               label=('tau=%g, eps=%.1e' % (t, math.exp(-math.pi*om))) if i % 2 == 0 else None)
    b.plot(-5, 0, 'r*', ms=9, label='seed (-5, 0) = lower homogeneous data')
    th = np.linspace(-np.pi/2, np.pi/2, 50)
    rho0 = 1/(2*C0)
    b.plot(-rho0 + rho0*np.cos(th + np.pi), rho0*np.sin(th + np.pi), 'r:', lw=1, label='osculating circle at A_hom (rho = 0.287)')
    b.set_aspect('equal')
    b.set_xlabel('mu = (U - U0)/gamma^2')
    b.set_ylabel('nu = (F - F0)/gamma^(3/2)')
    b.set_title('Corner K -> K_*: limiting order sets in the scaled axis plane (floating point)', fontsize=9)
    b.legend(fontsize=6, loc='upper center', bbox_to_anchor=(0.5, -0.3), ncol=2)
    fig.tight_layout()
    fig.subplots_adjust(bottom=0.12)
    fig.savefig(out / 'figure_handover.png', dpi=105)


if __name__ == '__main__':
    main()
