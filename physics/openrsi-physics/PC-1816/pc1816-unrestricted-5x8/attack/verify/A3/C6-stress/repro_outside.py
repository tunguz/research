#!/usr/bin/env python3
"""C6 stress test, step 1: reproduce outside_region.py (track A3) and SAVE the realizations.

Same realizer (archived nonmax/real3.py, imported read-only), same seeds
(seed0 = 55_000 + 100*k, starts 0..27), same tolerance (real3.TOL = 1e-20).
Difference: starts are run in batches of `workers` and a core stops at its first
batch containing a success (so best residuals of realized cores may differ from the
archived run; realized/not-realized is what is compared).  Non-realized cores run all
28 starts, exactly as in the archived run.

Usage: python -B repro_outside.py STATE.json --out repro_outside.json --workers 2
"""
import argparse
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import numpy as np  # noqa: E402
from multiprocessing import Pool  # noqa: E402
import real3 as R3  # noqa: E402


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], max(len(parts), 1), parts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--starts', type=int, default=28)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(a.state))
    sel = [(k, C) for k, (C, i) in enumerate(zip(st['cores'], st['core_info'])) if i['kind'] != 'exact']
    rows = []
    t0 = time.time()
    with Pool(a.workers) as pool:
        for k, C in sel:
            ce, Pc, _ = compress([tuple(map(tuple, e)) for e in C])
            seeds = [55_000 + 100 * k + j for j in range(a.starts)]
            best = (np.inf, None, None)
            used = 0
            for b in range(0, a.starts, a.workers):
                jobs = [(Pc, ce, s, {}) for s in seeds[b:b + a.workers]]
                res = pool.map(R3.one_start, jobs)
                used += len(jobs)
                for (c, z), s in zip(res, seeds[b:b + a.workers]):
                    if c < best[0]:
                        best = (c, z, s)
                if best[0] < R3.TOL:
                    break
            c, z, s = best
            row = {'core': k, 'edges': [list(map(list, e)) for e in ce], 'P': Pc, 'realized': bool(c < R3.TOL),
                   'residual2': float(c), 'seed': s, 'starts_used': used,
                   'z': (z.tolist() if z is not None else None)}
            if z is not None:
                U, g, _ = R3.unpack(z, Pc)
                sa = np.sort(np.sqrt(g))[::-1]
                sa = sa / sa[0]
                row.update({'g': g.tolist(), 'amplitudes_s1_1': sa.tolist(), 'triangle_slack': float(sa[1] + sa[2] - 1),
                            's1/s3': float(1 / sa[2])})
            rows.append(row)
            print(json.dumps({kk: v for kk, v in row.items() if kk not in ('z', 'edges')}), flush=True)
            json.dump({'partial': True, 'rows': rows}, open(a.out, 'w'))
    real = [r for r in rows if r['realized']]
    out = {'partial': False, 'tested': len(rows), 'realized': len(real),
           'realized_violating_triangle': sum(r['triangle_slack'] < 0 for r in real),
           'realized_inside_region': sum(r['triangle_slack'] > 0 and r['s1/s3'] <= 26 for r in real),
           'time_s': time.time() - t0, 'starts': a.starts, 'workers': a.workers, 'rows': rows}
    json.dump(out, open(a.out, 'w'))
    print({k: v for k, v in out.items() if k != 'rows'})


if __name__ == '__main__':
    main()
