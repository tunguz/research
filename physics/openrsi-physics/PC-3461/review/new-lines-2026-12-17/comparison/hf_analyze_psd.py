"""Tables of the two-mode test (hf_psd.py output). FLOATING POINT. Run: python3 hf_analyze_psd.py SCRATCH/data OUT"""
import glob
import pickle
import sys

import numpy as np


def main():
    files = sorted(glob.glob(sys.argv[1] + '/psd_K*.pkl'), key=lambda f: float(f.split('psd_K')[1][:-4]))
    f = open(sys.argv[2], 'w')
    P = lambda *a: print(*a, file=f)
    P('# Two-mode test on the core |r| <= 3 (FLOATING POINT)\n')
    P('mu_min, mu_max: extreme Rayleigh quotients int calV Y^2 / int Y^2 over all solutions Y of Y\'\' + V Y = 0 on the core;')
    P('PSD <=> mu_min >= 0. Bases: dil (dilation at both core ends), hyb (dilation at a, translation at b), sL (fixed s).')
    P('E_L: left end (r > 3) with the own mode and dilation; E_R: right end (r < -3) with the Robin solution and')
    P('translation, Robin term included; both normalised by the core norm of the same solution. "step": best tanh-step')
    P('time (pointwise sign in the core achieved). Samples: 60 rays x 26 points (rho/R = 0.03, 0.09, 18 in 0.12-0.95,')
    P('6 in depth 10^-1.5 ... 10^-6.5).\n')
    P('K | samples out / dip | PSD dil (out) | PSD hyb (out) | PSD sL (out) | sweep >= pi (out) | PSD dil (dip) | '
      'median mu_min/mu_max dil (out) | E_L >= 0 (out) | E_R(sR) >= 0 (out) | core_L > 0 (out) | max |E_R|/core_L (core_L > 0) | step: core sign (out) | dil: core sign (out)')
    tot = dict(out=0, psd=0)
    for fn in files:
        d = pickle.load(open(fn, 'rb'))
        K, Tc = d['meta']['K'], d['meta']['Tc']
        pts = [p for ray in d['rays'] for p in ray['pts']]
        out = [p for p in pts if p['Theta'] > Tc]
        dip = [p for p in pts if p['Theta'] <= Tc]
        m = lambda L, key: np.mean([key(p) for p in L]) if L else np.nan
        tot['out'] += len(out)
        tot['psd'] += sum(p['psd_dil'][2] for p in out)
        cp = [p for p in out if p['core_L'] > 0]
        P('%.10g | %d / %d | %.1f %% | %.1f %% | %.1f %% | %.1f %% | %.1f %% | %.2f | %.1f %% | %.1f %% | %.1f %% | %.1e | %.1f %% | %.1f %%' % (
            K, len(out), len(dip), 100*m(out, lambda p: p['psd_dil'][2]), 100*m(out, lambda p: p['psd_hyb'][2]),
            100*m(out, lambda p: p['psd_sL'][2]), 100*m(out, lambda p: p['sweep'] >= np.pi),
            100*m(dip, lambda p: p['psd_dil'][2]),
            np.median([p['psd_dil'][0]/p['psd_dil'][1] for p in out]),
            100*m(out, lambda p: p['EL_dil'] >= 0), 100*m(out, lambda p: p['ER_sR'] >= 0),
            100*len(cp)/len(out), np.max([abs(p['ER_sR'])/p['core_L'] for p in cp]),
            100*m(out, lambda p: p['step'][1] == 0), 100*m(out, lambda p: p['core_dil'])))
    P('\nall levels: %d samples outside the dip, PSD (dil) at %d' % (tot['out'], tot['psd']))
    # failures of PSD outside the dip
    P('\n## PSD failures (dil) outside the dip by depth bin, all levels: failures / samples')
    bins = [(0.0, 0.6), (0.6, 0.95), (0.95, 0.999), (0.999, 1.0)]
    for fn in files:
        d = pickle.load(open(fn, 'rb'))
        K, Tc = d['meta']['K'], d['meta']['Tc']
        pts = [p for ray in d['rays'] for p in ray['pts'] if p['Theta'] > Tc]
        cells = []
        for a, b in bins:
            sel = [p for p in pts if a <= p['rr'] < b]
            cells.append('%d/%d' % (sum(not p['psd_dil'][2] for p in sel), len(sel)))
        rays = sorted(set(ray['iray'] for ray in d['rays'] for p in ray['pts'] if p['Theta'] > Tc and not p['psd_dil'][2]))
        P('%.10g | ' % K + ' | '.join('[%g,%g): %s' % (a, b, c) for (a, b), c in zip(bins, cells)) + ' | rays: %s' % rays)
    P('\n## Samples outside the dip where the dilation-based core matrix is not PSD')
    P('K | ray | rho/R | Theta - Theta_c | mu_min | mu_max | sweep/pi')
    for fn in files:
        d = pickle.load(open(fn, 'rb'))
        K, Tc = d['meta']['K'], d['meta']['Tc']
        for ray in d['rays']:
            for p in ray['pts']:
                if p['Theta'] > Tc and not p['psd_dil'][2]:
                    P('%.10g | %d | %.7f | %.4f | %.3g | %.3g | %.2f' % (K, ray['iray'], p['rr'], p['Theta'] - Tc,
                                                                    p['psd_dil'][0], p['psd_dil'][1], p['sweep']/np.pi))
    f.close()


if __name__ == '__main__':
    main()
