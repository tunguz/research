#!/usr/bin/env python3
"""C6 stress test, step 4: fresh region-restricted multistart on the numerical cores.

Track A2's region realizer (attack/state/cores/region_real.py, imported read-only),
closed mode, m = 13, NEW seeds (990_000 + 1000*k), `starts` LM starts + 2 polishes +
interior_retry, i.e. RR.test.  Order: cores realized outside the region (repro file)
first, then the remaining numerical cores, under a wall-clock budget.  A realization
strictly inside the region would contradict "none inside" / the CEGAR block.

Usage: python -B region_more.py --repro repro_outside.json --out region_more.json --starts 60 --budget 900 --workers 1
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
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
import numpy as np  # noqa: E402
from multiprocessing import Pool  # noqa: E402
import region_real as RR  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repro', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--starts', type=int, default=60)
    ap.add_argument('--budget', type=float, default=900)
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--mode', default='closed')
    a = ap.parse_args()
    rows = json.load(open(a.repro))['rows']
    order = [r for r in rows if r['realized']] + [r for r in rows if not r['realized']]
    out = []
    t0 = time.time()
    with Pool(a.workers) as pool:
        for r in order:
            if time.time() - t0 > a.budget:
                break
            edges = [tuple(map(tuple, e)) for e in r['edges']]
            t1 = time.time()
            ok, c, z = RR.test(edges, r['P'], pool, starts=a.starts, m=13, seed0=990_000 + 1000 * r['core'],
                               mode=a.mode, max_nfev=1500, polish=2, polish_nfev=20000)
            info = RR.Problem(r['P'], edges, 13, a.mode).state_info(z) if z is not None else None
            row = {'core': r['core'], 'realized_outside': r['realized'], 'inside_ok': bool(ok), 'residual2': float(c),
                   'state': None if info is None else info['amplitudes_s1_1'],
                   'active': None if info is None else info['active'], 'time_s': time.time() - t1}
            if ok:
                row['z'] = z.tolist()
            out.append(row)
            print(json.dumps(row), flush=True)
            json.dump({'partial': True, 'rows': out}, open(a.out, 'w'))
    res = {'partial': False, 'tested': len(out), 'tested_realized_outside': sum(r['realized_outside'] for r in out),
           'inside_found': [r['core'] for r in out if r['inside_ok']],
           'min_residual2': min(r['residual2'] for r in out) if out else None,
           'starts': a.starts, 'mode': a.mode, 'time_s': time.time() - t0, 'rows': out}
    json.dump(res, open(a.out, 'w'), indent=1)
    print({k: v for k, v in res.items() if k != 'rows'})


if __name__ == '__main__':
    main()
