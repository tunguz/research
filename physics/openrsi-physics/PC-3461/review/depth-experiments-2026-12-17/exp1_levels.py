"""Experiment 1, second pass: the order-n solutions on every normal of the stable curve.

For each trace written by exp1_depth.py, each curve point and each order n = 1..14, the
crossing of the normal line {A_* - d nu, d > 0} with the order-n set I = n + 1 is located by
bisection in log d, starting from the bracketing samples of the first pass. Integer levels of the
real phase are exactly the order-n solutions, whatever convention is used for the fractional part,
so these distances d_n(sigma) do not depend on that convention. Every sign change of I - (n + 1)
along the sampled normal is recorded (more than one would mean that the order-n set is not a
graph over the stable curve there).

Output: SCRATCH/levels_K<K>_b<branch>.npz with arrays dn (points x 15) and ncross (points x 15).

Run:  python3 exp1_levels.py SCRATCH [processes]
"""
import math
import os
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
SCRATCH = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'exp1_scratch'
NMAX = 14


def job(path):
    import exp1_depth as E
    z = np.load(path)
    K = float(z['K'])
    Ahi, Alo, nu, D, I = z['Ahi'], z['Alo'], z['nu'], z['D'], z['I']
    # only the arc from A_hom to A_dbl (first sign change of G''(0)); see exp1_analysis.py
    A0 = z['A']
    g0, p0 = np.exp(A0[:, 0]), np.exp(A0[:, 1])
    dd = K/(2*g0*p0) - 2*(1 - g0)*(p0 - g0)
    s0 = np.sign(np.median(dd[1:min(20, len(dd))]))
    flip = np.where((np.arange(len(dd)) > 3) & (np.sign(dd) != s0))[0]
    n = flip[0] if len(flip) else len(dd)
    dn = np.full((n, NMAX + 1), np.nan)
    ncross = np.zeros((n, NMAX + 1), int)
    t0 = time.time()

    def Iat(i, d):
        o = E.shot(tuple(Ahi[i]), (Alo[i][0] - d*nu[i][0], Alo[i][1] - d*nu[i][1]), K, mode=1)
        return o[14] if (o[0] == -1 and o[1] == 1) else np.nan

    for i in range(n):
        row = I[i]
        for nn in range(1, NMAX + 1):
            lev = nn + 1
            s = row - lev
            idx = [k for k in range(len(D) - 1)
                   if np.isfinite(s[k]) and np.isfinite(s[k + 1]) and (s[k] > 0) != (s[k + 1] > 0)]
            ncross[i, nn] = len(idx)
            if not idx:
                continue
            k = idx[0]
            a, b = math.log(D[k]), math.log(D[k + 1])          # I(a) > lev > I(b)
            fa = s[k]
            ok = True
            for _ in range(40):
                c = 0.5*(a + b)
                v = Iat(i, math.exp(c))
                if not np.isfinite(v):
                    ok = False
                    break
                if (v - lev > 0) == (fa > 0):
                    a = c
                else:
                    b = c
                if b - a < 1e-9:
                    break
            if ok:
                dn[i, nn] = math.exp(0.5*(a + b))
    out = SCRATCH / path.name.replace('trace_', 'levels_')
    np.savez_compressed(out, dn=dn, ncross=ncross)
    return '%s: %d points, %.0f s' % (path.name, n, time.time() - t0)


def main():
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    ks = os.environ.get('EXP1_KS', '')
    paths = sorted(SCRATCH.glob('trace_K*.npz'))
    if ks:
        keep = {'trace_K%g_' % float(x) for x in ks.split(',')}
        paths = [p for p in paths if any(p.name.startswith(k) for k in keep)]
    with Pool(procs) as pool:
        for msg in pool.imap_unordered(job, paths):
            print(msg, flush=True)


if __name__ == '__main__':
    main()
