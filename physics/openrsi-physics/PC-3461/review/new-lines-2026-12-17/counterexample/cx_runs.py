"""Near-integer decreasing runs of It along rays: find the true 1-D extremum on the ray between the bracketing
samples (bounded Brent search in log distance) and compare with the integer. Floating point.

Run:  python cx_runs.py SCRATCH subdir K [nworst=4]     (needs CX_LIB)
"""
import math
import pathlib
import sys

import numpy as np
from scipy.optimize import minimize_scalar

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C  # noqa: E402
import cx_analyze as A  # noqa: E402


def main():
    scratch, sub, K = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3]
    nworst = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    path = scratch/sub/('K%s.npz' % K)
    rep = A.analyze(str(path))
    z = np.load(path)
    Kf = float(z['K'])
    c = z['c']
    for margin, lo_, hi_, th, fr in rep['runs_ge4'][:nworst] + [r for r in rep['worst_runs'][:nworst] if r[2] < A.NMIN + 1]:
        i = int(np.argmin(np.abs(z['theta'] - th)))
        e = np.array([math.cos(z['theta'][i]), math.sin(z['theta'][i])])
        rho_s = z['rho_s'][i]
        It = np.where(z['out'][i, :, 1] == 2, z['out'][i, :, 3], np.nan)
        d = z['dist'][i]
        g = ~np.isnan(It) & ~np.isnan(d)
        Itg, dg = It[g], d[g]
        k1 = int(np.argmin(np.abs(Itg - hi_)))          # start of the run (local max on the ray)
        k2 = int(np.argmin(np.abs(Itg - lo_)))          # end of the run (local min on the ray)
        L = round(0.5*(lo_ + hi_))

        def f(logd, sgn):
            A_ = c + (rho_s - math.exp(logd))*e
            o = C.shot(A_[0], A_[1], Kf, want=2)
            return sgn*o[3] if o[1] == 2 else np.inf
        res = []
        for k, sgn in ((k1, -1.0), (k2, +1.0)):
            a = math.log(dg[max(k - 1, 0)])
            b = math.log(dg[min(k + 1, len(dg) - 1)])
            r = minimize_scalar(f, bounds=(min(a, b), max(a, b)), args=(sgn,), method='bounded',
                                options=dict(xatol=1e-10))
            res.append(sgn*r.fun)
        print('K=%s ray theta=%.5f rho/rho_s=%.6f: grid run [%.6f, %.6f]; true local max %.6f, true local min %.6f '
              'on the ray; integer %d; double crossing: %s'
              % (K, th, fr, lo_, hi_, res[0], res[1], L, 'YES' if res[1] < L < res[0] else 'no'), flush=True)


if __name__ == '__main__':
    main()
