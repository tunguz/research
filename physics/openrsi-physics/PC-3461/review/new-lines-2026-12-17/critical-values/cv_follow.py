"""Continuation in K of the critical points found away from the basin minimum.  FLOATING POINT.

From a converged critical point at K0, step K geometrically (factor STEP, both directions) with a warm-started
Newton (cv_newton.py).  A branch ends where Newton fails or the point leaves its type; the end is then
bisected in K (6 halvings of log K).  Recorded along the branch: K, value, type, normalized Hessian
eigenvalues, depth.

Run: python cv_follow.py DATA OUT.npy SPEC [SPEC ...]
SPEC = phase:K0:x:y  (start point in the scaled frame X) or phase:K0:refined_<file>:index.
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_newton as NW   # noqa: E402

STEP = float(__import__("os").environ.get("CV_STEP", "1.03"))
KMIN, KMAX = 1e-9, 0.0438


def run(phase, K, X, typ):
    r = NW.newton(phase, K, X, maxit=60, tol=1e-9)
    ok = r['status'] == 'converged' and r['type'] == typ
    return ok, r


def follow(args):
    phase, K0, X0 = args
    r0 = NW.newton(phase, K0, X0, maxit=40, tol=1e-9)
    if r0['status'] != 'converged':
        return dict(phase=phase, K0=K0, ok=False, start=r0)
    typ = r0['type']
    branch = [(K0, r0['T'], r0['ev_n'][0], r0['ev_n'][1], r0['rel_depth'], r0['X'].copy())]
    ends = {}
    for direction in (+1, -1):
        K, X, Xprev, Kprev = K0, r0['X'].copy(), None, None
        while True:
            Kn = K*STEP**direction
            if not (KMIN < Kn < KMAX):
                ends[direction] = ('range', K)
                break
            Xg = X if Xprev is None else X + (X - Xprev)*(math.log(Kn/K)/math.log(K/Kprev))
            ok, r = run(phase, Kn, Xg, typ)
            if not ok:
                # bisect in log K between K (ok) and Kn (fail)
                a, b = K, Kn
                Xa = X
                for _ in range(8):
                    c = math.sqrt(a*b)
                    okc, rc = run(phase, c, Xa, typ)
                    if okc:
                        a, Xa = c, rc['X']
                        branch.append((c, rc['T'], rc['ev_n'][0], rc['ev_n'][1], rc['rel_depth'], rc['X'].copy()))
                    else:
                        b = c
                ends[direction] = ('lost', a, b, r['status'], r.get('type'))
                break
            branch.append((Kn, r['T'], r['ev_n'][0], r['ev_n'][1], r['rel_depth'], r['X'].copy()))
            Xprev, Kprev = X, K
            X, K = r['X'], Kn
    branch.sort(key=lambda t: t[0])
    return dict(phase=phase, K0=K0, ok=True, type=typ, branch=branch, ends=ends)


def main():
    DATA = pathlib.Path(sys.argv[1])
    outf = sys.argv[2]
    jobs = []
    for spec in sys.argv[3:]:
        ph, K0, x, y = spec.split(':')
        jobs.append((ph, float(K0), np.array([float(x), float(y)])))
    with Pool(2) as pool:
        res = pool.map(follow, jobs, chunksize=1)
    np.save(DATA/outf, np.array(res, dtype=object), allow_pickle=True)
    for r in res:
        if not r['ok']:
            print(r['phase'], r['K0'], 'start failed', r['start']['status'])
            continue
        br = np.array([t[:5] for t in r['branch']])
        print('%s %s from K0=%g: %d points, K in [%.4g, %.4g], value in [%.6f, %.6f]; ends %s'
              % (r['phase'], r['type'], r['K0'], len(br), br[:, 0].min(), br[:, 0].max(), br[:, 1].min(),
                 br[:, 1].max(), r['ends']))
        for t in r['branch']:
            print('   K=%.6e  T=%.6f  ev_n=(%.3e, %.3e)  depth/R=%.3e' % t[:5])


if __name__ == '__main__':
    main()
