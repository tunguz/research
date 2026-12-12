#!/usr/bin/env python3
"""C5 audit, part 2 (Pool(2)): known patterns of nonmax/test_real2.py through region_real.

(a) per-start statistics (12 starts per pattern and mode, max_nfev 1500): how many starts reach
    squared residual < TOL strictly inside the triangle condition;
(b) region_real.test(...) exactly as in selftest.py (32 starts, m=13, polish=2, polish_nfev=5000),
    for m = 13 and m = 15, both modes, with describe() of the returned point.
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '../../../..'))
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import region_real as RR  # noqa: E402
from test_real2 import CASES  # noqa: E402  (same four patterns as selftest.py)


def main():
    out = {'per_start': [], 'test': []}
    with Pool(2) as pool:
        for name, E, P in CASES:
            for mode in ('closed', 'open'):
                jobs = [(P, E, 13, mode, 1000 + s, 1500, {}) for s in range(12)]
                rows = []
                for c, z, nf, sd in pool.imap_unordered(RR.one_start, jobs):
                    pb = RR.Problem(P, E, 13, mode)
                    inf = pb.describe(z, E)
                    rows.append(dict(seed=sd, cost=c, interior=bool(RR.interior(inf)),
                                     slack=inf['triangle_slack'], active=inf['active'],
                                     dmin=inf['min_ray_distance_across_settings'],
                                     polar=inf['max_edge_residual_after_polar']))
                nreal = sum(1 for r in rows if r['cost'] < RR.TOL and r['interior'])
                ncoinc = sum(1 for r in rows if r['cost'] < RR.TOL and r['interior'] and r['dmin'] < 1e-8)
                print(f'[per-start] {name} [{mode}]: interior sub-tol {nreal}/12, of which with coincident rays '
                      f'{ncoinc}; min cost {min(r["cost"] for r in rows):.1e}, max cost {max(r["cost"] for r in rows):.1e}',
                      flush=True)
                out['per_start'].append(dict(name=name, mode=mode, n_interior_subtol=nreal, n_coincident=ncoinc,
                                             rows=rows))
        for m in (13, 15):
            for name, E, P in CASES:
                for mode in ('closed', 'open'):
                    t = time.time()
                    ok, c, z = RR.test(E, P, pool, 32, m=m, mode=mode, polish=2, polish_nfev=5000)
                    inf = RR.Problem(P, E, m, mode).describe(z, E)
                    print(f'[test m={m}] {name} [{mode}]: ok={ok} res2={c:.2e} amps={np.round(inf["amplitudes_s1_1"], 5)} '
                          f'active={inf["active"]} slack={inf["triangle_slack"]:.2e} '
                          f'dmin={inf["min_ray_distance_across_settings"]:.1e} ({time.time() - t:.1f}s)', flush=True)
                    out['test'].append(dict(m=m, name=name, mode=mode, ok=ok, cost=c, info=inf))
    json.dump(out, open(os.path.join(HERE, 'v2_results.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
