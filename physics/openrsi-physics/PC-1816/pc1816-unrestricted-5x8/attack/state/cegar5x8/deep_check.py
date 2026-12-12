#!/usr/bin/env python3
"""Deeper re-test of the numerical cores with the smallest least residual.

For each selected core: (1) continue LM from the stored best point (closed mode) for many
more evaluations; (2) region_real.interior_retry from that point (pushes the state strictly
inside the triangle condition, both modes); (3) a fresh open-mode run (the strict triangle
edge only approached as a limit).  A realization strictly inside the region (< TOL) would
mean the core was blocked wrongly.

Usage: python -B deep_check.py results/state.json --n 8 --out results/deep_check.json
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from cegar5x8 import RR, CG, Pool, np  # noqa: E402


def polish_job(args):
    P, edges, m, z, nfev = args
    pb = RR.Problem(P, edges, m, 'closed')
    c, z2, nf = pb.solve(max_nfev=nfev, z0=np.asarray(z, float))
    return c, z2.tolist(), pb.state_info(z2)


def retry_job(args):
    P, edges, m, z, nfev = args
    rr = RR.interior_retry(P, edges, m, np.asarray(z, float), None, nfev, RR.TOL)
    return None if rr is None else (rr[0], rr[1].tolist())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--n', type=int, default=8)
    ap.add_argument('--m', type=int, default=13)
    ap.add_argument('--workers', type=int, default=7)
    ap.add_argument('--polish-nfev', type=int, default=100000)
    ap.add_argument('--open-starts', type=int, default=70)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(a.state))
    rows = sorted([(i['residual2'], k, C, i) for k, (C, i) in enumerate(zip(st['cores'], st['core_info']))
                   if i['kind'] != 'exact' and i.get('z_best')], key=lambda r: r[0])[:a.n]
    t0 = time.time()
    out = []
    with Pool(a.workers) as pool:
        jobs = []
        for res, k, C, i in rows:
            ce, Pc, _ = CG.compress([tuple(map(tuple, e)) for e in C])
            jobs.append((Pc, ce, a.m, i['z_best'], a.polish_nfev))
        pol = pool.map(polish_job, jobs)
        ret = pool.map(retry_job, [(P, e, m, z if p[0] >= res else p[1], 40000)
                                   for (P, e, m, z, _), p, (res, *_r) in zip(jobs, pol, rows)])
        for (res, k, C, i), job, p, r in zip(rows, jobs, pol, ret):
            Pc, ce = job[0], job[1]
            ok, c_open, z_open, costs = RR.test(ce, Pc, pool, starts=a.open_starts, m=a.m, seed0=777_000 + 1000 * k,
                                                mode='open', max_nfev=3000, polish=3, polish_nfev=30000,
                                                return_all=True)
            inf_open = RR.Problem(Pc, ce, a.m, 'open').state_info(z_open) if z_open is not None else None
            row = {'core': k, 'n_edges': len(C), 'settings': Pc, 'loop_residual2': res,
                   'loop_state': i.get('state'), 'loop_active': i.get('active'),
                   'deep_polish_residual2': p[0], 'deep_polish_state': p[2]['amplitudes_s1_1'],
                   'deep_polish_active': p[2]['active'], 'deep_polish_triangle_slack': p[2]['triangle_slack'],
                   'interior_retry_realized': r is not None, 'interior_retry_residual2': None if r is None else r[0],
                   'open_mode_realized': bool(ok), 'open_mode_residual2': float(c_open),
                   'open_mode_state': None if inf_open is None else inf_open['amplitudes_s1_1'],
                   'open_mode_triangle_slack': None if inf_open is None else inf_open['triangle_slack']}
            out.append(row)
            print(json.dumps(row), flush=True)
    res = {'tested': len(out), 'any_realized_inside': any(r['interior_retry_realized'] or r['open_mode_realized']
                                                          for r in out),
           'time_s': time.time() - t0, 'rows': out}
    json.dump(res, open(a.out, 'w'), indent=1)
    print({k: v for k, v in res.items() if k != 'rows'})


if __name__ == '__main__':
    main()
