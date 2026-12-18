"""Newton refinement of all discrete critical points found by cv_grid.py.  FLOATING POINT.

Run:  python cv_refine.py DATA PHASE [procs]       PHASE in th50, th60, it, it1440
Reads DATA/grid_*.npy, writes DATA/refined_<PHASE>.npy (list of dicts) and prints a summary.
Environment: RP_SCRATCH, CX_LIB (see cv_phase.py).
"""
import math
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_newton as NW   # noqa: E402
import cv_phase as P     # noqa: E402

DATA = pathlib.Path(sys.argv[1])
PHASE = sys.argv[2]
PROCS = int(sys.argv[3]) if len(sys.argv) > 3 else 2
SRC = {'th50': 'grid_theta_f0.50.npy', 'th60': 'grid_theta_f0.60.npy', 'it': 'grid_it_census.npy',
       'it1440': 'grid_it_census1440.npy'}[PHASE]
PH = 'it' if PHASE.startswith('it') else PHASE


def start_point(K, c, kind):
    lev = P.Level(K)
    if c['i'] < 0:
        return lev.Xc + np.array([1e-3, 0.7e-3])
    if kind == 'theta':
        e = np.array([math.cos(c['ang']), math.sin(c['ang'])])
        return lev.Xc + c['rho']*c['R']*e
    e = np.array([math.cos(c['ang']), math.sin(c['ang'])])
    A = lev.Ac + c['rho']*c['R']*e
    return lev.X(A)


def job(args):
    K, c, kind = args
    X0 = start_point(K, c, kind)
    t0 = time.time()
    try:
        r = NW.newton(PH, K, X0)
    except Exception as ex:      # noqa: BLE001
        r = dict(status='error:' + str(ex))
    r['seed'] = dict((k, c[k]) for k in ('type', 'i', 'k', 'val', 'ang', 'rho', 'hole', 'edge', 'big'))
    r['K'] = K
    r['time'] = time.time() - t0
    return r


def main():
    recs = list(np.load(DATA/SRC, allow_pickle=True))
    kind = 'it' if PHASE.startswith('it') else 'theta'
    jobs = []
    for rec in recs:
        for c in rec['crit']:
            if c['big']:
                continue
            jobs.append((rec['K'], c, kind))
    print(PHASE, len(jobs), 'seeds', flush=True)
    t0 = time.time()
    with Pool(PROCS) as pool:
        res = pool.map(job, jobs, chunksize=1)
    np.save(DATA/('refined_%s.npy' % PHASE), np.array(res, dtype=object), allow_pickle=True)
    print('done %.0f s' % (time.time() - t0))
    for r in sorted(res, key=lambda r: (r['K'], r['seed']['ang'] if np.isfinite(r['seed']['ang']) else -1)):
        s = r['seed']
        line = 'K=%-12.8g seed %-6s v=%-8.4f a=%.4f rho=%.6f%s -> %-9s' % (
            r['K'], s['type'], s['val'], s['ang'], s['rho'], ' H' if s['hole'] else '', r['status'])
        if r['status'] == 'converged':
            line += ' %-6s T=%.6f a=%.4f r=%.5g depth/R=%.2e gn=%.1e ev_n=(%.2e, %.2e)' % (
                r['type'], r['T'], r['ang'], r['r'], r['rel_depth'], r['gn'], r['ev_n'][0], r['ev_n'][1])
        elif 'T' in r:
            line += ' last T=%.4f depth/R=%.2e gn=%.2e it=%d' % (r['T'], r['rel_depth'], r['gn'], r['it'])
        print(line)


if __name__ == '__main__':
    main()
