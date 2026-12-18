"""Parallel-line census in the three corner charts at fixed small K (floating point).

As K -> 0 the rays from c(K) that reach a corner of the shooting region become parallel lines there
(README, section 3). This script samples It along those limiting lines directly. Corner charts:
  V1 (face g = 0): lines of constant kappa = log(D/p), direction (-2, 1) in A = (log g, log p);
  V2 (face p = 0): lines of constant kappa = log(g/D), direction ( 1,-2);
  V3 (face D = 0): lines of constant kappa = log(p/g), direction ( 1, 1).
Each line starts at the point of the line closest to c(K) and is sampled exactly like a census ray
(cx_census.ray_job: star-shape march, stable-curve bisection, 48 linear + 12/decade depth samples,
adaptive refinement to |dIt| <= 0.2).

Run:  python sk_lines.py OUTDIR K chart kappa0,kappa1,nlines [procs=2] [extra=k0,k1,n]
Needs CX_LIB and the counterexample scripts (cx_census.py, cx_lib.py) in the same folder.
Output: OUTDIR/lines_<chart>_K<K>.npz with the same arrays as a census file plus kappa.
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C          # noqa: E402
import cx_census as CC      # noqa: E402

DIRS = {'V1': (-2.0, 1.0), 'V2': (1.0, -2.0), 'V3': (1.0, 1.0)}
# kappa as a linear function of A: kappa = w . A + const(K)
W = {'V1': (-1.0, -2.0), 'V2': (2.0, 1.0), 'V3': (-1.0, 1.0)}


def kappa_of(chart, A, K):
    lg, lp = A
    lD = math.log(K/2) - lg - lp
    return {'V1': lD - lp, 'V2': lg - lD, 'V3': lp - lg}[chart]


def start_point(chart, kappa, K):
    c = C.centre(K)
    w = np.array(W[chart])
    k0 = kappa_of(chart, c, K)
    return c + (kappa - k0)*w/np.dot(w, w)


def job(args):
    K, chart, kap = args
    d = np.array(DIRS[chart]); th = math.atan2(d[1], d[0])
    s = start_point(chart, kap, K)
    r = CC.ray_job((K, s, [th]))[0]
    r['kappa'] = kap; r['start'] = s
    return r


def main():
    out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    K = float(sys.argv[2]); chart = sys.argv[3]
    k0, k1, nl = sys.argv[4].split(',')
    kaps = list(np.linspace(float(k0), float(k1), int(nl)))
    procs = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    if len(sys.argv) > 6:
        e0, e1, ne = sys.argv[6].split(',')
        kaps += list(np.linspace(float(e0), float(e1), int(ne)))
    kaps = np.array(sorted(set(kaps)))
    with Pool(procs) as pool:
        rays = pool.map(job, [(K, chart, k) for k in kaps], chunksize=4)
    n = len(rays)
    ns = max(len(r['dist']) for r in rays if r['ok'])
    dist = np.full((n, ns), np.nan); o = np.full((n, ns, 16), np.nan)
    rho_s = np.full(n, np.nan); starts = np.zeros((n, 2)); ntrans = np.zeros(n, dtype=int)
    for i, r in enumerate(rays):
        starts[i] = r['start']; ntrans[i] = r['ntrans']
        if r['ok']:
            dist[i, :len(r['dist'])] = r['dist']; o[i, :len(r['dist'])] = r['out']; rho_s[i] = r['rho_s']
    d = np.array(DIRS[chart]); th = math.atan2(d[1], d[0])
    np.savez_compressed(out/('lines_%s_K%.3g.npz' % (chart, K)), K=K, chart=chart, kappa=kaps, start=starts,
                        theta=th, rho_s=rho_s, dist=dist, out=o, ntrans=ntrans, ok=np.array([r['ok'] for r in rays]))
    print('done', chart, K, n, 'lines', flush=True)


if __name__ == '__main__':
    main()
