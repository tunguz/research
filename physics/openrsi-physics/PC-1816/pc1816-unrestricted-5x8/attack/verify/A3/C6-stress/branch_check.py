#!/usr/bin/env python3
"""C6 stress test, step 3: replay of the branch_metric_power statement.

Track A3 states (no saved artifact): depth 0 of branch_metric_power.obstruction agrees with
find_obstruction on all cores, and depth <= 2 certifies 0 of the numerical cores.
Here: (a) depth 0 vs find_obstruction (L = 6, distinct rays) on ALL current cores
(165 preloaded + 418 new = 583); (b) depth 1 and depth 2 (max_branch 40) on the numerical
cores (133 preloaded + 134 new), in the order: the 64 cores realized outside the region
first (from repro_outside.json), then the remaining ones, under a wall-clock budget.
Also the same with distinct=False at depth 0 on the realized ones.

Usage: python -B branch_check.py --repro repro_outside.json --out branch_check.json --budget 900 --workers 2
"""
import argparse
import json
import os
import sys
import time

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cegar5x8'))
sys.path.insert(1, os.path.join(ROOT, 'followup'))
from multiprocessing import Pool  # noqa: E402
from branch_metric_power import obstruction  # noqa: E402
from check_metric_power_cores import find_obstruction  # noqa: E402

L = 6


def job_d0(C):
    a = find_obstruction(5, C, L, True) is not None
    r, n = obstruction(5, C, L=L, distinct=True, depth=0)
    rc, _ = obstruction(5, C, L=L, distinct=False, depth=0)
    ac = find_obstruction(5, C, L, False) is not None
    return a, r is not None, ac, rc is not None


def job_deep(args):
    C, depth = args
    t0 = time.time()
    r, n = obstruction(5, C, L=L, distinct=True, depth=depth, max_branch=40)
    return r is not None, n, time.time() - t0, (r if r is not None else None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repro', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--budget', type=float, default=900)
    ap.add_argument('--workers', type=int, default=2)
    a = ap.parse_args()
    pre = json.load(open(os.path.join(ROOT, 'attack/state/cegar5x8/preload_cores.json')))['cores']
    st = json.load(open(os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')))
    allc = [('pre', i, c['edges'], c['kind']) for i, c in enumerate(pre)] + \
           [('new', k, C, inf['kind']) for k, (C, inf) in enumerate(zip(st['cores'], st['core_info']))]
    t0 = time.time()
    out = {'d0': None, 'deep': []}
    with Pool(a.workers) as pool:
        res = pool.map(job_d0, [[tuple(map(tuple, e)) for e in C] for _, _, C, _ in allc], chunksize=8)
        mism = [(s, i) for (s, i, _, _), (x, y, xc, yc) in zip(allc, res) if x != y or xc != yc]
        kind_mism = [(s, i, kd) for (s, i, _, kd), (x, y, xc, yc) in zip(allc, res)
                     if (kd == 'exact') != x]
        out['d0'] = {'cores': len(allc), 'find_obstruction_distinct_true': sum(r[0] for r in res),
                     'depth0_distinct_true': sum(r[1] for r in res), 'mismatches_d0_vs_find': mism,
                     'find_coincident_true': sum(r[2] for r in res), 'depth0_coincident_true': sum(r[3] for r in res),
                     'stored_kind_vs_find_obstruction_mismatch': kind_mism[:50],
                     'n_kind_mismatch': len(kind_mism), 'time_s': time.time() - t0}
        print(out['d0'], flush=True)
        json.dump(out, open(a.out, 'w'), indent=1)
        rep = json.load(open(a.repro))['rows']
        realized = [r['core'] for r in rep if r['realized']]
        num_new = [k for s, k, C, kd in allc if s == 'new' and kd != 'exact']
        num_pre = [i for s, i, C, kd in allc if s == 'pre' and kd != 'exact']
        order = [('new', k) for k in realized] + [('new', k) for k in num_new if k not in realized] + \
                [('pre', i) for i in num_pre]
        lookup = {(s, i): C for s, i, C, _ in allc}
        for depth in (1, 2):
            items = order
            it = pool.imap(job_deep, [([tuple(map(tuple, e)) for e in lookup[key]], depth) for key in items])
            done = 0
            for key, (ok, n, dt, r) in zip(items, it):
                out['deep'].append({'src': key[0], 'core': key[1], 'depth': depth, 'certified': ok, 'nodes': n,
                                    'time_s': dt, 'realized_outside': key[0] == 'new' and key[1] in realized,
                                    'tree': r})
                done += 1
                if done % 10 == 0:
                    json.dump(out, open(a.out, 'w'), indent=1)
                    print(depth, done, sum(d['certified'] for d in out['deep']), round(time.time() - t0), flush=True)
                if time.time() - t0 > a.budget * (0.4 if depth == 1 else 1.0):
                    break
            pool.terminate() if False else None
    deep = out['deep']
    out['summary'] = {d: {'tested': sum(x['depth'] == d for x in deep),
                          'certified': sum(x['certified'] for x in deep if x['depth'] == d),
                          'certified_realized_outside': sum(x['certified'] for x in deep
                                                            if x['depth'] == d and x['realized_outside'])}
                      for d in (1, 2)}
    out['time_s'] = time.time() - t0
    json.dump(out, open(a.out, 'w'), indent=1)
    print(out['summary'])


if __name__ == '__main__':
    main()
