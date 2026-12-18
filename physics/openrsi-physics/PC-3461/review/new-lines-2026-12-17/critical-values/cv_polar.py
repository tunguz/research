"""Polar grid of a phase from c(K), PL critical points and Newton refinement.  FLOATING POINT.

Rays from c(K) in the scaled frame; R(angle) by bisection on the side of the stable curve; samples at
rho = r/R: NLIN linear in (0, 0.95] (with 6 log-spaced points below 0.05), then 1 - rho = 10^-u for
u = 1.3 .. UMAX step 1/PERDEC.
Full circle (closed disk, Euler check) or a window of angles around the direction of A_dbl (local: side rays
skipped; angles sinh-spaced so that they are dense at the A_dbl direction).

Run: python cv_polar.py OUTDIR PHASE K1,K2,... [NRAYS] [mode: full | dbl:W] [UMAX] [procs]
Writes OUTDIR/polar_<phase>_K<K>_<mode>.npz and prints the critical points.
"""
import math
import os
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_morse as MO    # noqa: E402
import cv_newton as NW   # noqa: E402
import cv_phase as P     # noqa: E402

NLIN = int(os.environ.get('CV_NLIN', '60'))
PERDEC = int(os.environ.get('CV_PERDEC', '4'))


def rho_grid(umax):
    lo = list(10**np.linspace(-3, math.log10(0.05), 6, endpoint=False))
    lin = list(np.linspace(0.05, 0.95, NLIN - 6))
    us = np.arange(1.3 + 1.0/PERDEC, umax + 1e-9, 1.0/PERDEC)
    return np.array(lo + lin + list(1 - 10**(-us)))


def ray(args):
    phase, K, ang, rhos = args
    lev = P.Level(K)
    R = lev.R(ang, r_pt=0.0, r_guess=None, rel=1e-3)
    # refine R so that the deepest sample is resolved: depth accuracy 2 % at the deepest sample
    R = lev.R(ang, r_pt=R*rhos[-1], r_guess=R, rel=0.02)
    e = np.array([math.cos(ang), math.sin(ang)])
    vals = np.full(len(rhos), np.nan)
    for k, rr in enumerate(rhos):
        vals[k] = P.value(phase, K, lev.A(lev.Xc + rr*R*e))
    return R, vals


def main():
    outdir = pathlib.Path(sys.argv[1])
    outdir.mkdir(parents=True, exist_ok=True)
    phase = sys.argv[2]
    Ks = [float(x) for x in sys.argv[3].split(',')]
    N = int(sys.argv[4]) if len(sys.argv) > 4 else 240
    mode = sys.argv[5] if len(sys.argv) > 5 else 'full'
    umax = float(sys.argv[6]) if len(sys.argv) > 6 else 9.0
    procs = int(sys.argv[7]) if len(sys.argv) > 7 else 2
    rhos = rho_grid(umax)
    for K in Ks:
        t0 = time.time()
        lev = P.Level(K)
        vd = lev.fr.Xdbl - lev.Xc
        adbl = math.atan2(vd[1], vd[0]) % (2*math.pi)
        if mode == 'full':
            angs = (np.linspace(0, 2*math.pi, N, endpoint=False) + 0.123) % (2*math.pi)
            angs = np.sort(angs)
        else:
            W = float(mode.split(':')[1])
            t = np.linspace(-1, 1, N)
            angs = adbl + W*np.sinh(4*t)/math.sinh(4)
        with Pool(procs) as pool:
            res = pool.map(ray, [(phase, K, a, rhos) for a in angs], chunksize=4)
        Rs = np.array([r[0] for r in res])
        F = np.array([r[1] for r in res])
        fc = 0.5*(P.value(phase, K, lev.A(lev.Xc + [1e-7, 0])) + P.value(phase, K, lev.A(lev.Xc - [1e-7, 0])))
        Fp, hole = MO.prepare(F)
        crit, chi = MO.classify(Fp, fc)
        crit = MO.flag(crit, hole, Fp)
        if mode != 'full':
            crit = [c for c in crit if 1 <= c['i'] <= N - 2 and c['k'] >= 1]
        crit = [c for c in crit if not c['big']]
        # Newton from every PL critical point
        seeds = []
        for c in crit:
            if c['i'] < 0:
                X0 = lev.Xc + np.array([1e-3, 0.7e-3])
            else:
                e = np.array([math.cos(angs[c['i']]), math.sin(angs[c['i']])])
                X0 = lev.Xc + rhos[c['k']]*Rs[c['i']]*e
            seeds.append((phase, K, X0))
        with Pool(procs) as pool:
            refined = pool.map(newton_job, seeds, chunksize=1)
        tag = mode.replace(':', '')
        np.savez_compressed(outdir/('polar_%s_K%.6g_%s.npz' % (phase, K, tag)), K=K, phase=phase, angs=angs,
                            rhos=rhos, R=Rs, F=F, fc=fc, adbl=adbl, crit=np.array(crit, dtype=object),
                            refined=np.array(refined, dtype=object), chi=chi)
        nh = int(np.isnan(F).sum())
        print('%s K=%-10.6g %s %dx%d chi=%s NaN=%d  PL: %s  (%.0f s)' % (
            phase, K, mode, F.shape[0], F.shape[1], chi if mode == 'full' else '-', nh,
            {t: sum(c['mult'] for c in crit if c['type'] == t) for t in ('min', 'saddle', 'max')}, time.time() - t0),
            flush=True)
        uniq = []
        for c, r in zip(crit, refined):
            if r['status'] == 'converged':
                key = (r['type'], round(r['T'], 6))
                if key in [u[0] for u in uniq]:
                    continue
                uniq.append((key, r))
            else:
                print('     seed %-6s v=%.4f (i=%d,k=%d%s) -> %s gn=%.2e' % (
                    c['type'], c['val'], c['i'], c['k'], ' hole' if c['hole'] else '', r['status'],
                    r.get('gn', np.nan)))
        for key, r in uniq:
            print('     critical %-6s T=%.6f  depth/R=%.3e  ev_n=(%.2e, %.2e)  X=(%.6f, %.6f)' % (
                r['type'], r['T'], r['rel_depth'], r['ev_n'][0], r['ev_n'][1], r['X'][0], r['X'][1]))


def newton_job(a):
    phase, K, X0 = a
    return NW.newton(phase, K, X0, maxit=60, tol=1e-9)


if __name__ == '__main__':
    main()
