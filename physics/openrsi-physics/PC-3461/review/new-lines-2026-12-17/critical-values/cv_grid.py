"""Discrete critical points of the phases on the existing ray grids.  FLOATING POINT.

Sources (read-only):
  * Theta (mid-section Pruefer phase, f = 0.5 and 0.6): RAYS/rays_K<K>_c_f<f>.npz of the radial-phase study
    (rows[ray, sample, 2] = Theta, samples at fixed rho = r/R for every ray, centre value Tc);
  * It (half-time phase): CENSUS/<sub>/K<K>.npz of the counterexample search (base samples only; samples with
    u > 11 are dropped, as in that study; the centre value is computed by one shot just off c(K)).

Output: OUT/grid_<phase>.npz with one record per level and a text summary on stdout.

Run:  python cv_grid.py RAYS CENSUS OUT
Needs CX_LIB for the centre value of It.
"""
import glob
import math
import os
import pathlib
import re
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_morse as MO   # noqa: E402

RAYS = pathlib.Path(sys.argv[1])
CENSUS = pathlib.Path(sys.argv[2])
OUT = pathlib.Path(sys.argv[3])
OUT.mkdir(parents=True, exist_ok=True)


def radial(f):
    recs = []
    for fn in sorted(glob.glob(str(RAYS/('rays_K*_c_f%.2f.npz' % f)))):
        d = dict(np.load(fn))
        K = float(d['K'])
        ang = np.mod(d['ang'], 2*math.pi)
        order = np.argsort(ang)
        rows = d['rows'][order]
        F = rows[:, :, 2].copy()
        rho = np.nanmax(rows[:, :, 0], axis=0)
        Fp, hole = MO.prepare(F)
        crit, chi = MO.classify(Fp, float(d['Tc']))
        crit = MO.flag(crit, hole, Fp)
        R = d['R'][order]
        for c in crit:
            c['ang'] = float(ang[order][c['i']]) if c['i'] >= 0 else float('nan')
            c['rho'] = float(rows[c['i'], c['k'], 0]) if c['k'] >= 0 else 0.0
            c['R'] = float(R[c['i']]) if c['i'] >= 0 else float('nan')
            c['dadbl'] = float((c['ang'] - d['adbl'] + math.pi) % (2*math.pi) - math.pi) if c['i'] >= 0 else float('nan')
        recs.append(dict(K=K, chi=chi, crit=crit, N=F.shape[0], M=F.shape[1], adbl=float(d['adbl']),
                         Tc=float(d['Tc']), Ts=float(d['Ts'])))
    return recs


def census(sub):
    import cx_lib as C
    recs = []
    for fn in sorted(glob.glob(str(CENSUS/sub/'K*.npz'))):
        d = dict(np.load(fn))
        K = float(d['K'])
        out, base, dist, rho_s = d['out'], d['base'], d['dist'], d['rho_s']
        N = out.shape[0]
        nb = base.sum(1)
        M0 = int(nb.max())
        F = np.full((N, M0), np.nan)
        DD = np.full((N, M0), np.nan)
        for i in range(N):
            sel = np.where(base[i])[0]
            o = out[i, sel]
            It = np.where(o[:, 1] == 2, o[:, 3], np.nan)
            F[i, :len(sel)] = It
            DD[i, :len(sel)] = dist[i, sel]/rho_s[i]          # distance from the curve, relative
        # keep u <= 11 (precision floor of that study)
        keep = np.nanmax(DD, axis=0) >= 10**-11*0.999
        F, DD = F[:, keep], DD[:, keep]
        c = d['c']
        # centre value: one shot just off c(K) (the divided mode is 0/0 at c itself)
        vals = []
        for e in ((1e-6, 0), (-1e-6, 0), (0, 1e-6), (0, -1e-6)):
            o = C.shot(c[0] + e[0], c[1] + e[1], K, want=2)
            if o[1] == 2:
                vals.append(o[3])
        fc = float(np.mean(vals))
        Fp, hole = MO.prepare(F)
        crit, chi = MO.classify(Fp, fc)
        crit = MO.flag(crit, hole, Fp)
        th = d['theta']
        for cc in crit:
            cc['ang'] = float(th[cc['i']]) if cc['i'] >= 0 else float('nan')
            cc['rho'] = float(1 - DD[cc['i'], cc['k']]) if cc['k'] >= 0 else 0.0
            cc['R'] = float(rho_s[cc['i']]) if cc['i'] >= 0 else float('nan')
        recs.append(dict(K=K, chi=chi, crit=crit, N=N, M=F.shape[1], fc=fc, sub=sub))
    return recs


def summary(name, recs):
    print('==', name)
    for r in sorted(recs, key=lambda r: r['K']):
        cr = r['crit']
        nm = sum(1 for c in cr if c['type'] == 'min')
        ns = sum(c['mult'] for c in cr if c['type'] == 'saddle')
        nx = sum(1 for c in cr if c['type'] == 'max')
        clean = [c for c in cr if not (c['hole'] or c['edge'] or c['big'])]
        print('K=%-12.10g grid %dx%d chi=%d  min %d saddle %d max %d | clean: %s'
              % (r['K'], r['N'], r['M'], r['chi'], nm, ns, nx,
                 ' '.join('%s(%.3f@a%.3f,rho%.6f)' % ({'min':'m','max':'X','saddle':'s'}[c['type']], c['val'], c['ang'], c['rho']) for c in clean[:12])
                 + (' ...+%d' % (len(clean) - 12) if len(clean) > 12 else '')))


if __name__ == '__main__':
    which = sys.argv[4] if len(sys.argv) > 4 else 'all'
    if which in ('all', 'theta'):
        for f in (0.5, 0.6):
            recs = radial(f)
            np.save(OUT/('grid_theta_f%.2f.npy' % f), np.array(recs, dtype=object), allow_pickle=True)
            summary('Theta f=%.2f' % f, recs)
    if which in ('all', 'it'):
        for sub in ('census', 'census1440', 'sector'):
            if sub == 'sector':
                continue        # sectors are not closed disks; treated separately
            recs = census(sub)
            np.save(OUT/('grid_it_%s.npy' % sub), np.array(recs, dtype=object), allow_pickle=True)
            summary('It ' + sub, recs)
