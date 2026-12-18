"""Smallest normalized gradient near seeds where Newton did not converge.  FLOATING POINT.

For a seed X0 (a PL critical point of a grid) minimise  gn(X) = |grad Theta(X)| * depth(X) / (omega/(pi gamma))
over the disk |X - X0| <= RAD * depth(X0) by Nelder-Mead (penalty outside), starting from X0 and from the
best point of the failed Newton path.  A converged critical point has gn ~ 1e-8; gn of order 1 is the generic
deep-end slope.  A minimum well above 0 on the disk (with the minimiser inside) is evidence that there is no
critical point there; a minimum on the rim says only that the disk has none.

Run: python cv_gnmin.py IN.npy OUT.npy [RAD] [procs]   IN: list of dicts with phase, K, X0 (and optional tag)
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_newton as NW   # noqa: E402
import cv_phase as P     # noqa: E402


def gn_at(phase, K, lev, X, Rg, scale):
    ang, r = lev.polar(X)
    Rr = lev.R(ang, r_pt=r, r_guess=Rg[0])
    if not np.isfinite(Rr) or Rr <= r:
        return 1e3, np.nan
    Rg[0] = Rr
    depth = Rr - r
    h = 2e-3*depth
    fx = [P.value(phase, K, lev.A(X + h*np.array(e, dtype=float))) for e in ((1, 0), (-1, 0), (0, 1), (0, -1))]
    if not np.all(np.isfinite(fx)):
        return 1e3, np.nan
    g = np.array([(fx[0] - fx[1])/(2*h), (fx[2] - fx[3])/(2*h)])
    return float(np.linalg.norm(g)*depth/scale), depth


def job(a):
    phase, K, X0, RAD, tag = a['phase'], a['K'], np.asarray(a['X0'], float), a.get('RAD', 0.5), a.get('tag', '')
    lev = P.Level(K)
    scale = lev.fr.om/(math.pi*lev.fr.gam)
    Rg = [None]
    g0, d0 = gn_at(phase, K, lev, X0, Rg, scale)
    rad = RAD*d0

    def obj(Y):
        X = X0 + rad*Y
        pen = max(0.0, np.linalg.norm(Y) - 1.0)
        v, _ = gn_at(phase, K, lev, X, Rg, scale)
        return math.log(v + 1e-14) + 100*pen
    best = minimize(obj, np.zeros(2), method='Nelder-Mead',
                    options=dict(xatol=1e-3, fatol=1e-3, maxfev=150,
                                 initial_simplex=np.array([[0.0, 0.0], [0.25, 0.0], [0.0, 0.25]])))
    Xb = X0 + rad*best.x
    gb, db = gn_at(phase, K, lev, Xb, Rg, scale)
    T = P.value(phase, K, Xb if False else lev.A(Xb))
    # a final Newton from the best point
    nw = NW.newton(phase, K, Xb, maxit=40, tol=1e-9)
    return dict(phase=phase, K=K, tag=tag, gn0=g0, gn_min=gb, on_rim=bool(np.linalg.norm(best.x) > 0.98),
                X=Xb, T=T, depth=db, depth0=d0, newton=nw['status'], newton_T=nw.get('T'), newton_gn=nw.get('gn'),
                newton_type=nw.get('type'))


def main():
    jobs = list(np.load(sys.argv[1], allow_pickle=True))
    RAD = float(sys.argv[3]) if len(sys.argv) > 3 else 0.5
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    for j in jobs:
        j['RAD'] = RAD
    with Pool(procs) as pool:
        res = pool.map(job, jobs, chunksize=1)
    np.save(sys.argv[2], np.array(res, dtype=object), allow_pickle=True)
    for r in res:
        print('%-4s K=%-10.6g %-28s gn(seed)=%.2e  min gn on disk=%.2e%s  T=%.4f depth=%.2e  Newton from there: %s%s'
              % (r['phase'], r['K'], r['tag'], r['gn0'], r['gn_min'], ' (rim)' if r['on_rim'] else '', r['T'],
                 r['depth'], r['newton'], (' %s T=%.6f' % (r['newton_type'], r['newton_T'])) if r['newton'] == 'converged' else ''))


if __name__ == '__main__':
    main()
