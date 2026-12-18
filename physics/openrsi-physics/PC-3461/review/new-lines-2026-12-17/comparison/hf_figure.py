"""Figure of the comparison study (FLOATING POINT). Run: python3 hf_figure.py SCRATCH/data OUT.png"""
import glob
import math
import pickle
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt   # noqa: E402
import numpy as np                # noqa: E402

TIMES = ('sL', 'sR', 'dil', 'vol', 'rt', 'pass05', 'pass20')
COL = dict(sL='C0', sR='C1', dil='C2', vol='C3', rt='C4', pass05='C5', pass20='C6')


def main():
    datadir, outpng = sys.argv[1], sys.argv[2]
    surv = sorted((pickle.load(open(f, 'rb')) for f in glob.glob(datadir + '/survey_K*.pkl')),
                  key=lambda d: d['meta']['K'])
    fig, axs = plt.subplots(2, 2, figsize=(13, 9))
    # (a), (b): profiles at K = 0.02
    d = [x for x in surv if abs(x['meta']['K'] - 0.02) < 1e-12][0]
    ray = [r for r in d['rays'] if r['profiles']][0]
    profs = sorted(ray['profiles'], key=lambda p: p['rr'])
    for ax, target in zip(axs[0], (0.5, 0.999)):
        p = min(profs, key=lambda q: abs(math.log(1 - q['rr']) - math.log(1 - target)))
        s, r = p['s'], p['r']
        core = np.abs(r) <= 3
        for nm in ('sL', 'dil', 'pass20'):
            cv = p['cv'][nm]
            sc = np.max(np.abs(cv[core]))
            ax.plot(s[core], cv[core]/sc, color=COL[nm], lw=1, label='%s (scale %.2g)' % (nm, sc))
        for n, Y in p['Y'].items():
            ax.plot(s, Y**2/np.max(Y**2), 'k', lw=0.7, alpha=0.6, label='Y_%d^2' % n)
            break
        ax.plot(s[core], p['V'][core]/10, 'm:', lw=0.8, label='V/10')
        ax.axhline(0, color='gray', lw=0.5)
        ax.set_xlim(s[core][0], s[core][-1])
        ax.set_ylim(-1.05, 1.05)
        ax.set_xlabel('proper distance s (core |r| <= 3)')
        ax.set_title('(%s) K = 0.02, ray %d, rho/R = %.6g: matched variation calV (scaled)' % (
            'a' if target == 0.5 else 'b', ray['iray'], p['rr']), fontsize=9)
        ax.legend(fontsize=7, loc='lower right')
    # (c) pass rate in the core vs rho/R, pooled
    ax = axs[1, 0]
    edges = [0.1, 0.3, 0.6, 0.9, 0.99, 0.9999, 1.0]
    xs = np.arange(len(edges) - 1)
    for nm in TIMES:
        ys = []
        for a, b in zip(edges[:-1], edges[1:]):
            sel = [p for x in surv for rr in x['rays'] for p in rr['pts']
                   if p['ok'] and p['Theta'] > x['meta']['Tc'] and a <= p['rr'] < b and p['z'].get(nm) is not None]
            ys.append(100*np.mean([p['z'][nm]['C'][0] == 0 for p in sel]) if sel else np.nan)
        ax.plot(xs, ys, 'o-', color=COL[nm], label=nm)
    ax.set_xticks(xs)
    ax.set_xticklabels(['%g-%g' % (a, b) for a, b in zip(edges[:-1], edges[1:])], fontsize=7)
    ax.set_xlabel('rho/R')
    ax.set_ylabel('% of samples with calV >= 0 on the core')
    ax.set_title('(c) pointwise sign on the core, outside the dip, 12 levels pooled', fontsize=9)
    ax.legend(fontsize=7)
    # (d) two-mode test map at K = 1e-4
    ax = axs[1, 1]
    psd = [pickle.load(open(f, 'rb')) for f in glob.glob(datadir + '/psd_K0.0001.pkl')]
    if psd:
        q = psd[0]
        Tc = q['meta']['Tc']
        for ray in q['rays']:
            for p in ray['pts']:
                x = p['rr']*math.cos(ray['ang'])
                y = p['rr']*math.sin(ray['ang'])
                if p['Theta'] <= Tc:
                    c, mk = '0.7', '.'
                elif not p['psd_dil'][2]:
                    c, mk = 'r', 'x'
                elif p['core_dil']:
                    c, mk = 'g', '.'
                else:
                    c, mk = 'b', '.'
                ax.plot(x, y, mk, color=c, ms=4)
        ax.set_aspect('equal')
        ax.set_title('(d) K = 1e-4, (rho/R) e(angle): grey dip; green calV_dil >= 0 on core;\n'
                     'blue core sign fails but two-mode matrix PSD; red not PSD', fontsize=9)
    plt.tight_layout()
    plt.savefig(outpng, dpi=90)


if __name__ == '__main__':
    main()
