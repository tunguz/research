#!/usr/bin/env python3
"""s3-profiles of the weakest cores with the independent formulation (indep.py).

For each target s3 (s1 = 1) the state is pinned to s3 (c = 0 in a chart with m_eff = 1/(2 s3))
and s2 in [max(s3, 1-s3), 1] plus all unitaries are optimized (TRF, own seeds).  Targets below
h = 1/(2m) lie OUTSIDE the admissible region and only show the trend toward degeneration.
usage: python profile_s3.py OUT.json NSTART NFEV [src:idx,... f1,f2,...]
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C1-independent')
from indep import Core, haar, load_cores  # noqa: E402

WEAK = [('5x8', 43), ('5x8', 100), ('5x8', 131), ('5x8', 127), ('5x8', 125), ('5x8', 114),
        ('4x11', 22), ('4x11', 16), ('4x11', 13)]
FACTORS = [0.5, 1.0, 1.5, 2.0, 3.0]


def run_fixed_s3(edges, s3, seed, nfev):
    co = Core(edges, 1.0 / (2 * s3))
    rng = np.random.default_rng(seed)
    W = np.array([haar(rng) for _ in range(co.P)])
    z0 = np.concatenate([rng.normal(scale=0.05, size=9 * co.P), [0.0, rng.uniform()]])
    lb = np.concatenate([np.full(9 * co.P, -np.inf), [0.0, 0.0]])
    ub = np.concatenate([np.full(9 * co.P, np.inf), [1e-13, 1.0]])
    res = least_squares(co.fun, z0, jac=co.jac, args=(W,), method='trf', bounds=(lb, ub),
                        xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    d = co.describe(res.x, W)
    return co.cost_at(res.x, W), d['s2'], d['s3']


def main():
    global WEAK, FACTORS
    out, NSTART, NFEV = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if len(sys.argv) > 5:   # optional: comma-separated src:idx list and comma-separated factors
        WEAK = [(k.split(':')[0], int(k.split(':')[1])) for k in sys.argv[4].split(',')]
        FACTORS = [float(f) for f in sys.argv[5].split(',')]
    cores = {(c['source'], c['index']): c for c in load_cores()}
    try:
        results = json.load(open(out))
    except Exception:
        results = {}
    for src, idx in WEAK:
        c = cores[(src, idx)]
        h = 1.0 / (2 * c['m'])
        key = f'{src}:{idx}'
        results.setdefault(key, {})
        for f in FACTORS:
            fk = f'{f:g}'
            if fk in results[key]:
                continue
            t0 = time.time()
            runs = [run_fixed_s3(c['edges'], f * h, 9_100_000 + 100 * idx + 10 * FACTORS.index(f) + k, NFEV)
                    for k in range(NSTART)]
            runs.sort()
            results[key][fk] = {'s3': f * h, 'inside_region': f >= 1.0, 'best': runs[0][0],
                                'best_s2': runs[0][1], 'all': [r[0] for r in runs]}
            json.dump(results, open(out, 'w'), indent=1)
            print(key, 's3 = %.3g h' % f, 'best %.3e (s2 %.5f)' % (runs[0][0], runs[0][1]),
                  'next %.3e' % (runs[1][0] if len(runs) > 1 else np.nan), '%.1fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
