"""Resolve the decreasing runs of It on the limiting lines near A_dbl (corner V1), floating point.

For kappa in a fine grid, the line of constant kappa = log(D/p) (sk_lines.py) is sampled with tighter
refinement (|dIt| <= 0.05, 10 rounds); every decreasing run is then resolved by a bounded 1-D search for the
true local maximum and minimum of It along the line (in the variable u = -log10(distance to the stable
curve / rho_s)). Reported: the true extrema, the integer between or nearest to them, and whether the line
crosses that integer level three times.
Mode 'rays' (6th argument): instead of the line of constant kappa, use the ray from c(K) through the point of
the stable curve of the limiting picture with D/p = e^kappa (face coordinates of K = 1e-12, LINESREF file;
the corner picture does not depend on K to 1e-7 below K = 1e-9). The ray is started 8 units before that point,
so that very small K (long rays) can be used.
Mode 'theta': the list is of ray angles theta, rays from c(K) as in the census.
Run: python sk_dip.py OUT.txt K kappa0,kappa1,n [procs=2] [lines|rays LINESREF|theta]
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np
from scipy.optimize import minimize_scalar

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C          # noqa: E402
import cx_census as CC      # noqa: E402
import sk_lines as SL       # noqa: E402

CC.DI_MAX = 0.05
CC.REFINE = 10


REF = {}


def _init(ref):
    REF.update(ref)


def target(kap, K):
    """Face point of the limiting stable curve at log(D/p) = kap, as axis data A at level K."""
    ks, sg = REF['kappa'], REF['sigma']
    sig = float(np.interp(kap, ks, sg))
    lp, lD = sig - kap/2, sig + kap/2
    return np.array([math.log(K/2) - lp - lD, lp])


def job(args):
    K, kap, mode = args
    if mode == 'lines':
        d = np.array(SL.DIRS['V1']); th = math.atan2(d[1], d[0]); e = np.array([math.cos(th), math.sin(th)])
        s = SL.start_point('V1', kap, K)
    elif mode == 'theta':                      # kap is the ray angle itself; the ray starts at c(K)
        th = kap; e = np.array([math.cos(th), math.sin(th)]); s = C.centre(K)
    else:
        c = C.centre(K); A = target(kap, K); v = A - c; R = float(np.hypot(*v)); e = v/R
        th = math.atan2(e[1], e[0]); s = c + (R - 8.0)*e
    r = CC.ray_job((K, s, [th]))[0]
    if not r['ok']:
        return kap, None
    rs = r['rho_s']; dist = r['dist']; o = r['out']
    good = (o[:, 1] == 2) & (dist >= 1e-11*rs)
    It = o[good, 3]; dd = dist[good]
    u = -np.log10(dd/rs)

    def f(uu):
        A = s + rs*(1 - 10.0**(-uu))*e
        oo = C.shot(A[0], A[1], K, want=2)
        return oo[3] if (oo[0] == -1 and oo[1] == 2) else np.nan
    res = []
    k = 0
    while k < len(It) - 1:
        if It[k + 1] < It[k]:
            k1 = k
            while k < len(It) - 1 and It[k + 1] < It[k]:
                k += 1
            if It[k1] - It[k] > 1e-6 and It[k1] > 1:
                # true local max near k1, true local min near k
                a0, b0 = u[max(k1 - 1, 0)], u[min(k1 + 1, len(u) - 1)]
                mx = minimize_scalar(lambda x: -f(x), bounds=(a0, b0), method='bounded', options={'xatol': 1e-10})
                a1, b1 = u[max(k - 1, 0)], u[min(k + 1, len(u) - 1)]
                mn = minimize_scalar(f, bounds=(a1, b1), method='bounded', options={'xatol': 1e-10})
                hi, lo = -mx.fun, mn.fun
                integer = math.floor(hi) if math.floor(hi) > lo else None
                nearest = round(0.5*(hi + lo))
                marg = min(abs(hi - nearest), abs(lo - nearest)) if integer is None else 0.0
                res.append((float(hi), float(lo), float(mx.x), float(mn.x), integer, float(marg)))
        else:
            k += 1
    return kap, res


def main():
    out = sys.argv[1]; K = float(sys.argv[2]); k0, k1, n = sys.argv[3].split(',')
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    mode = sys.argv[5] if len(sys.argv) > 5 else 'lines'
    if mode == 'rays':
        z = dict(np.load(sys.argv[6])); e = np.array([math.cos(float(z['theta'])), math.sin(float(z['theta']))])
        A = z['start'] + z['rho_s'][:, None]*e[None, :]
        lp = A[:, 1]; lD = math.log(float(z['K'])/2) - A[:, 0] - A[:, 1]
        o = np.argsort(lD - lp)
        REF['kappa'] = (lD - lp)[o]; REF['sigma'] = ((lp + lD)/2)[o]
    kaps = np.linspace(float(k0), float(k1), int(n))
    with Pool(procs, initializer=_init, initargs=(dict(REF),)) as pool:
        allres = pool.map(job, [(K, k, mode) for k in kaps], chunksize=2)
    what = {'lines': 'V1 lines of constant kappa', 'theta': 'rays from c(K) at angle theta (column kappa)'}.get(
        mode, 'rays from c(K) through the limiting stable curve at D/p = e^kappa')
    lines = ['K=%.0e, %s, kappa in [%s, %s] (%s values): decreasing runs of It resolved by 1-D search' % (K, what, k0, k1, n),
             'columns: kappa, true local max of It (u), true local min (u), integer level crossed three times (if any), margin to the nearest integer']
    worst = []
    for kap, res in allres:
        if res is None:
            lines.append('%.4f  line not ok' % kap); continue
        for hi, lo, ux, un, integer, marg in res:
            lines.append('%.6f  max %.6f (u=%.3f)  min %.6f (u=%.3f)  triple crossing of %s  margin %.2e'
                         % (kap, hi, ux, lo, un, integer, marg))
            worst.append((marg, kap, hi, lo, integer))
    worst.sort()
    lines.append('smallest margins: ' + str([(round(float(w[0]), 6), round(float(w[1]), 6), round(w[2], 5), round(w[3], 5), w[4]) for w in worst[:8]]))
    lines.append('lines with a triple crossing of an integer level: %d' % sum(1 for w in worst if w[4] is not None))
    pathlib.Path(out).write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines[-2:]))


if __name__ == '__main__':
    main()
