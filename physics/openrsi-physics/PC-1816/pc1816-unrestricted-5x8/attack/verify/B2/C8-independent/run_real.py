#!/usr/bin/env python3
"""Driver: independent numerical re-check of the realizability part of claim C8.

usage: run_real.py STATE_JSON OUT_JSONL --stage {A,B} [--workers 2]
  stage A: every single-edge deletion of every core (method lm, up to 64 starts, stop at first
           realization) and every core at S = 7 (method lm, 64 starts).
  stage B: cores at S = 5 and S = 9 (lm, 32 starts) for the degeneration signature, and a second
           method (trf with hard bounds, S = 7, 32 starts) on every core and on every deletion that
           stage A left unrealized (read from OUT_JSONL of stage A via --prev).
Seeds are disjoint from the track's (777000.., 778000..).  Results are appended line by line.
"""
import argparse
import json
import os
import sys
import time
from multiprocessing import get_context

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def edges_from_json(lst):
    out = []
    for u, v in lst:
        u, v = tuple(u), tuple(v)
        out.append((u, v) if u < v else (v, u))
    return sorted(set(out))


def run_task(task):
    import myreal as M
    kind, k, d, S, method, starts, early, edges = task
    ce, Pc = M.compress(edges)
    best = (np.inf, None, None, None)
    found_at = None
    t0 = time.time()
    n = 0
    for s in range(starts):
        seed = 31_000_000 + 100_000 * k + 1000 * (d + 1) + 10_000_000 * (method == 'trf') + int(S) * 7 + s * 3
        try:
            c, V, g, l = M.Prob(Pc, ce, S, method).solve(seed)
        except Exception:
            continue
        n += 1
        if c < best[0]:
            best = (c, V, g, l)
        if c < M.TOL and found_at is None:
            found_at = s
            if early:
                break
    c, V, g, l = best
    row = {'kind': kind, 'core': k, 'drop': d, 'S': S, 'method': method, 'starts_run': n,
           'best_residual2': float(c), 'realizable': bool(c < M.TOL), 'found_at_start': found_at,
           'seconds': round(time.time() - t0, 2)}
    if V is not None:
        row['l'] = [float(x) for x in l]
        row['l_at_bound'] = bool(np.max(np.abs(l)) > S - 1e-3)
        row['plain_residual2'] = M.plain_residual2(Pc, ce, V, g)
        # coincident-ray diagnostic: largest |<phi_u, phi_v>| between unit vectors of different settings
        Vn = V / np.linalg.norm(V, axis=1, keepdims=True)
        mx = 0.0
        for a in range(3 * Pc):
            for b in range(3 * Pc):
                if a // 3 < b // 3:
                    mx = max(mx, abs(np.vdot(Vn[a], Vn[b])))
        row['max_cross_overlap'] = float(mx)
        row['g_ratio_log'] = float(np.max(np.log(g)) - np.min(np.log(g)))
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('out')
    ap.add_argument('--stage', choices=['A', 'B'], required=True)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--prev', default=None)
    ap.add_argument('--trf-starts', type=int, default=32)
    a = ap.parse_args()
    st = json.load(open(a.state))
    cores = [edges_from_json(C) for C in st['cores']]
    tasks = []
    if a.stage == 'A':
        for k, C in enumerate(cores):
            for d, e in enumerate(C):
                T = [f for f in C if f != e]
                tasks.append(('drop', k, d, 7.0, 'lm', 64, True, T))
        for k, C in enumerate(cores):
            tasks.append(('core', k, -1, 7.0, 'lm', 64, False, C))
    else:
        unreal = set()
        if a.prev:
            for line in open(a.prev):
                r = json.loads(line)
                if r['kind'] == 'drop' and not r['realizable']:
                    unreal.add((r['core'], r['drop']))
        for k, C in enumerate(cores):
            tasks.append(('core', k, -1, 7.0, 'trf', a.trf_starts, False, C))
        for (k, d) in sorted(unreal):
            C = cores[k]
            T = [f for f in C if f != C[d]]
            tasks.append(('drop', k, d, 7.0, 'trf', a.trf_starts, True, T))
        for S in (5.0, 9.0):
            for k, C in enumerate(cores):
                tasks.append(('core', k, -1, S, 'lm', 32, False, C))
    t0 = time.time()
    done = 0
    with get_context('spawn').Pool(a.workers) as pool, open(a.out, 'a') as f:
        for row in pool.imap_unordered(run_task, tasks):
            f.write(json.dumps(row) + '\n'); f.flush()
            done += 1
            if done % 10 == 0 or done == len(tasks):
                print(f'[{time.time() - t0:6.0f}s] {done}/{len(tasks)}', flush=True)
    print('stage', a.stage, 'done', len(tasks), 'tasks', flush=True)


if __name__ == '__main__':
    main()
