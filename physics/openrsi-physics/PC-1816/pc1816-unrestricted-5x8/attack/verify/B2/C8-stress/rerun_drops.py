#!/usr/bin/env python3
"""C8 stress test, part 2: the 47 single-edge deletions that numeric_control.py reported as numerically
unrealizable (24 starts, seed0 = 778000, SMAX = 7).  Re-test each remainder with NEW seeds and more starts
(default 64, seeds disjoint from the track's), same SMAX = 7 and max_nfev = 1000, and record whether it
becomes realizable (residual^2 < real3.TOL = 1e-20).  A flip means the track's '47 still unrealizable'
count depends on the start budget, i.e. that remainder is NOT evidence of a smaller obstruction.

usage: PYTHONDONTWRITEBYTECODE=1 python rerun_drops.py [--workers 1] [--starts 64] [--part 0 --nparts 1]
"""
import argparse
import json
import os
import time

import numpy as np

import c8lib as L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--starts', type=int, default=64)
    ap.add_argument('--smax', type=float, default=7.0)
    ap.add_argument('--part', type=int, default=0)
    ap.add_argument('--nparts', type=int, default=1)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    out = a.out or os.path.join(L.HERE, f'rerun_drops_p{a.part}of{a.nparts}_smax{a.smax:g}.json')
    from multiprocessing import get_context
    st = json.load(open(os.path.join(L.B2, 'state_fresh.json')))
    ref = json.load(open(os.path.join(L.B2, 'numeric_control.json')))
    todo = []
    for k, row in enumerate(ref['rows']):
        for idx, d in enumerate(row['drop_one']):
            if not d['realizable']:
                todo.append((k, idx, d))
    todo = todo[a.part::a.nparts]
    rows = []
    t0 = time.time()
    with get_context('spawn').Pool(a.workers, initializer=L.init_worker, initargs=(a.smax,)) as pool:
        for k, idx, d in todo:
            C = L.edges_from_json(st['cores'][k])
            e = tuple(map(tuple, d['dropped']))
            e = (e[0], e[1]) if e[0] < e[1] else (e[1], e[0])
            assert e in C, (k, e)
            T = [f for f in C if f != e]
            ce, Pc, _ = L.compress(T)
            seed0 = 9_000_000 + 10_000 * k + 100 * idx
            jobs = [(Pc, ce, seed0 + j, a.smax, 1000) for j in range(a.starts)]
            res = sorted(pool.imap_unordered(L.one_seed, jobs), key=lambda r: r[1])
            seed, c, z = res[0]
            row = {'core': k, 'drop_index': idx, 'dropped': d['dropped'], 'track_best_residual2': d['best_residual2'],
                   'new_best_residual2': c, 'new_best_seed': seed, 'starts': a.starts, 'SMAX': a.smax,
                   'realizable_now': bool(c < 1e-20),
                   'n_starts_realizing': int(sum(r[1] < 1e-20 for r in res)),
                   'G': L.gparams(z, a.smax) if z is not None else None}
            rows.append(row)
            print(f'[{time.time() - t0:6.0f}s] core {k} drop {idx} {d["dropped"]}: track {d["best_residual2"]:.2e} '
                  f'-> new {c:.2e} realizable_now={row["realizable_now"]} ({row["n_starts_realizing"]}/{a.starts}) '
                  f'|s|/SMAX={[round(v, 3) for v in row["G"]["abs_s_over_smax"]] if row["G"] else None}', flush=True)
            with open(out, 'w') as f:
                json.dump({'rows': rows, 'done': len(rows), 'todo': len(todo)}, f, indent=1)
    flips = [(r['core'], r['drop_index']) for r in rows if r['realizable_now']]
    print(json.dumps({'tested': len(rows), 'flipped_to_realizable': len(flips), 'flips': flips}), flush=True)


if __name__ == '__main__':
    main()
