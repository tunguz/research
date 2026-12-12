#!/usr/bin/env python3
"""Fresh-seed numerical re-test of cores blocked numerically in the coincident-ray loop, plus a
positive control (main-run cores whose only certificate needs distinct rays: they should be
realizable in the region once rays may coincide).

Sequential (one process); uses track A2's region_real (closed mode, coincident rays allowed,
m = 13), with seeds disjoint from the loop's (loop: 7e6 * it + offsets; here 9e8 + ...).
For each core: `starts` random LM starts (nfev 1500), polish of the best 3 (nfev 20000), polish
of the loop's stored best point z_best (nfev 30000) when available, interior_retry for any sub-tol
point on the excluded triangle edge, and `open_starts` starts in open mode.
Usage: python -B retest_num.py OUT.json STARTS OPEN_STARTS spec [spec ...]
       spec = c:<index in coincident_state>  or  d:<index in state.json> (positive control)
"""
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
A3 = os.path.join(ROOT, 'attack/state/cegar5x8')
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(1, os.path.join(ROOT, 'followup'))
import region_real as RR  # noqa: E402
from check_metric_power_cores import find_obstruction  # noqa: E402

M = 13


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], max(len(parts), 1)


def run_core(edges, z_loop, starts, open_starts, seed0):
    ce, Pc = compress(edges)
    pb = RR.Problem(Pc, ce, M, 'closed')
    res = []
    ok_at = None
    t0 = time.time()
    for k in range(starts):
        c, z, _ = pb.solve(seed0 + k, 1500)
        res.append((c, z))
        if c < RR.TOL and RR.interior(pb.state_info(z)):
            ok_at = k + 1
            break
    res.sort(key=lambda r: r[0])
    best_c, best_z = res[0]
    pol = []
    if ok_at is None:
        for c0, z0 in res[:3]:
            c, z, _ = pb.solve(max_nfev=20000, z0=z0)
            pol.append(c)
            if c < best_c:
                best_c, best_z = c, z
        if z_loop is not None:
            c, z, _ = pb.solve(max_nfev=30000, z0=np.asarray(z_loop, float))
            pol.append(c)
            if c < best_c:
                best_c, best_z = c, z
    ok = ok_at is not None or (best_c < RR.TOL and RR.interior(pb.state_info(best_z)))
    retry = None
    if not ok and best_c < RR.TOL:
        rr = RR.interior_retry(Pc, ce, M, best_z, None, 20000, RR.TOL)
        retry = rr is not None
        if rr is not None:
            ok = True
            best_c, best_z = rr
    # open mode starts
    pbo = RR.Problem(Pc, ce, M, 'open')
    open_best, open_ok = np.inf, False
    if not ok:
        for k in range(open_starts):
            c, z, _ = pbo.solve(seed0 + 500_000 + k, 1500)
            if c < open_best:
                open_best = c
            if c < RR.TOL and RR.interior(pbo.state_info(z)):
                open_ok = True
                break
    info = pb.state_info(best_z)
    desc = pb.describe(best_z, ce) if ok else None
    return {'ok_closed': bool(ok), 'first_success_start': ok_at, 'best_residual2': float(best_c),
            'state': info['amplitudes_s1_1'], 'active': info['active'], 'triangle_slack': info['triangle_slack'],
            'polish_costs': [float(p) for p in pol], 'interior_retry_success': retry,
            'open_best_residual2': float(open_best), 'open_ok': open_ok,
            'min_ray_distance_across_settings': None if desc is None else desc['min_ray_distance_across_settings'],
            'starts_used': len(res), 'time_s': time.time() - t0}


def main():
    out_path, starts, open_starts = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    specs = sys.argv[4:]
    st = json.load(open(os.path.join(A3, 'results/coincident_state.json')))
    ms = json.load(open(os.path.join(A3, 'results/state.json')))
    out = []
    for sp in specs:
        kind, idx = sp.split(':')
        idx = int(idx)
        if kind == 'c':
            C, info = st['cores'][idx], st['core_info'][idx]
        else:
            C, info = ms['cores'][idx], ms['core_info'][idx]
        z_loop = info.get('z_best')
        r = run_core(C, z_loop, starts, open_starts, 900_000_000 + 10_000 * idx + (0 if kind == 'c' else 5_000_000))
        r.update({'spec': sp, 'n_edges': len(C), 'loop_kind': info['kind'], 'loop_residual2': info.get('residual2'),
                  'coincident_cert': find_obstruction(5, C, 6, False) is not None,
                  'distinct_cert': find_obstruction(5, C, 6, True) is not None})
        out.append(r)
        print(json.dumps(r), flush=True)
        json.dump(out, open(out_path, 'w'), indent=1)


if __name__ == '__main__':
    main()
