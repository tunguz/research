#!/usr/bin/env python3
"""K5 audit: independent adversarial search for the pdF bad-set maximum (complete family, K <= 5 support
points suffice by Caratheodory in R^4), plus the exhaustive 2-row family, plus positive controls.
Optimiser: scipy differential_evolution (population-based, global) on a soft-AND surrogate, then
Nelder-Mead polish on the hard grid objective, then exact latitude integration (indep.exact_area_fraction).
Usage: indep_search.py OUTNAME label1 label2 ...   (labels from SPECTRA)"""
import json, os, sys, time
import numpy as np
from scipy.optimize import differential_evolution, minimize
import indep as I

SPECTRA = {
    'v5': [1.0, 17 / 19, 2 / 19], 'v4': [1.0, 13 / 15, 2 / 15],
    's3': [1.0, 0.95, 0.08], 's4': [1.0, 0.99, 0.05],
    'cv5': [1.0, 1 - 0.16333199893226552, 0.16333199893226552],
    'cv4': [1.0, 1 - 0.19433508141945427, 0.19433508141945427],
    'cv6': [1.0, 1 - 0.1407350339519855, 0.1407350339519855],
    'e25': [1.0, 0.75, 0.25], 'e35': [1.0, 0.65, 0.35],
    'pc0': [1.0, 1.0, 0.2], 'pc1': [1.0, 0.7, 0.05],
}


def two_row_scan(s, na=361, nl=101, G=None):
    s1, s2, s3, S, Dl, T = I.spec(s)
    mu, b = Dl / S, s3 / S
    best = (-1, None)
    recs = []
    for al in np.linspace(0, np.pi, na):
        w1 = (1 - mu ** 2) / (2 * (1 - mu * np.cos(al)))
        w2 = 1 - w1
        h1 = np.array([np.sin(al), 0, np.cos(al)])
        h2 = (mu * np.array([0, 0, 1.0]) - w1 * h1) / w2
        h = np.stack([h1, h2 / np.linalg.norm(h2)])
        for lam in np.linspace(0, 1, nl):
            t = np.array([lam * b / w1, (1 - lam) * b / w2])
            v = I.bad_fraction_grid(h, t, s, G)
            if v > best[0]:
                best = (v, (float(al), float(lam), h, t))
    v, (al, lam, h, t) = best
    ex = I.exact_area_fraction(h, t, s)
    return dict(best_grid=v, alpha=al, lam=lam, exact=ex, h=h.tolist(), t=t.tolist())


def run_spectrum(lab, s, seeds, Ks, Gd, Gp, Gh):
    s = np.array(s)
    bmax = max(I.band_zone(s, l) for l in np.linspace(0, 1, 2001))
    bd = I.pdF_bound(s)
    rec = dict(label=lab, s=s.tolist(), bound=bd, band_max=bmax, band_over_bound=bmax / bd, runs=[])
    t0 = time.time()
    rec["two_row_scan"] = two_row_scan(s, G=Gp)
    print(lab, 'two-row scan', {k: v for k, v in rec['two_row_scan'].items() if k in ('best_grid', 'alpha', 'lam', 'exact')},
          'band_max', bmax, flush=True)
    for K in Ks:
        for sd in seeds:
            t1 = time.time()
            f = lambda x: -I.soft_bad(*I.frame_from_x(x, K, s)[1:3], s, Gd, 0.01)
            bounds = [(-2.5, 2.5)] * (4 * K) + [(-6, 6)] * K
            de = differential_evolution(f, bounds, seed=sd, popsize=12, maxiter=120, tol=1e-8, polish=False,
                                        mutation=(0.5, 1.0), recombination=0.8, init='sobol')
            x = de.x
            # polish: soft at lower temperature, then hard grid with Nelder-Mead
            o = minimize(lambda x: -I.soft_bad(*I.frame_from_x(x, K, s)[1:3], s, Gp, 0.002), x, method='Powell',
                         options=dict(maxiter=4000, xtol=1e-7, ftol=1e-10))
            x = o.x
            o = minimize(lambda x: -I.bad_fraction_grid(*I.frame_from_x(x, K, s)[1:3], s, Gp), x, method='Nelder-Mead',
                         options=dict(maxiter=3000, xatol=1e-7, fatol=1e-9, adaptive=True))
            x = o.x
            p, h, t, q = I.frame_from_x(x, K, s)
            assert I.check_frame(p, h, t, s)
            hard = I.bad_fraction_grid(h, t, s, Gh)
            r = dict(K=K, seed=sd, de_nfev=int(de.nfev), de_soft=float(-de.fun), grid_hard=hard,
                     grid_over_band=hard / bmax, seconds=time.time() - t1, x=x.tolist())
            rec['runs'].append(r)
            print(lab, json.dumps({k: v for k, v in r.items() if k != 'x'}), flush=True)
    # exact re-evaluation of the 4 best runs
    top = sorted(rec['runs'], key=lambda r: -r['grid_hard'])[:4]
    for r in top:
        p, h, t, q = I.frame_from_x(np.array(r['x']), r['K'], s)
        r['exact'] = I.exact_area_fraction(h, t, s)
        r['exact_over_band'] = r['exact'] / bmax
        r['frame_p_h_t'] = dict(p=p.tolist(), h=h.tolist(), t=t.tolist())
    best = max(top, key=lambda r: r['exact'])
    rec['best_exact'] = best['exact']
    rec['best_exact_over_band'] = best['exact'] / bmax
    rec['best_exact_over_bound'] = best['exact'] / bd
    rec['best_from'] = 'K=%d seed=%d' % (best['K'], best['seed'])
    rec['seconds'] = time.time() - t0
    print(lab, 'BEST exact', best['exact'], 'band_max', bmax, 'ratio', best['exact'] / bmax, 'bound', bd, flush=True)
    return rec


def main():
    name = sys.argv[1]
    labs = sys.argv[2:]
    Gd = I.fib_grid(3000, 0.37)
    Gp = I.fib_grid(30000, 1.1)
    Gh = I.fib_grid(200000, 2.3)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'indep_%s.json' % name)
    out = dict(spectra=[])
    for lab in labs:
        rec = run_spectrum(lab, SPECTRA[lab], seeds=(1, 2, 3), Ks=(3, 4, 5), Gd=Gd, Gp=Gp, Gh=Gh)
        out['spectra'].append(rec)
        json.dump(out, open(out_path, 'w'), indent=1)


if __name__ == '__main__':
    main()
