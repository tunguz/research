#!/usr/bin/env python3
"""C8 stress test, part 5: do the 'numerically unrealizable' single-edge-deletion remainders become
realizable once the Schmidt conditioning bound is relaxed?  A remainder that is exactly realizable at
SMAX = 11 (eigenvalue ratio up to e^22, still a valid Schmidt-rank-3 state) is NOT an obstruction.

For each remainder in rerun_drops_*.json: regenerate the best SMAX = 7 end point from its recorded seed
(deterministic), then continue LM from it at SMAX = 7 and SMAX = 11 (s held fixed when the bound changes),
max_nfev = NFEV, and classify:
  realizable    : residual^2 < 1e-20
  pinned        : residual^2 decreased and some |s|/SMAX > 0.99 (degenerate-limit signature)
  other         : neither

usage: PYTHONDONTWRITEBYTECODE=1 python relax_drops.py [--workers 1] [--nfev 3000] [--part 0 --nparts 1]
"""
import argparse
import glob
import json
import os
import time

import c8lib as L


def job(args):
    k, idx, Pc, ce, seed, nfev = args
    s0, c0, z0 = L.one_seed((Pc, ce, seed, 7.0, 1000))
    out = {'core': k, 'drop_index': idx, 'seed': seed, 'regen_residual2': c0, 'regen_G': L.gparams(z0, 7.0), 'steps': []}
    for s1 in (7.0, 11.0):
        c1, z1 = L.continue_from((Pc, ce, z0, 7.0, s1, nfev))
        out['steps'].append({'SMAX': s1, 'nfev': nfev, 'residual2': c1, 'G': L.gparams(z1, s1)})
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--nfev', type=int, default=3000)
    ap.add_argument('--part', type=int, default=0)
    ap.add_argument('--nparts', type=int, default=1)
    ap.add_argument('--first', type=int, default=0)
    ap.add_argument('--last', type=int, default=10**9)
    a = ap.parse_args()
    from multiprocessing import get_context
    st = json.load(open(os.path.join(L.B2, 'state_fresh.json')))
    src = []
    for fn in sorted(glob.glob(os.path.join(L.HERE, 'rerun_drops_p*_smax7.json'))):
        src += json.load(open(fn))['rows']
    src = [r for r in src if not r['realizable_now']]
    src = src[a.first:a.last][a.part::a.nparts]
    jobs = []
    for r in src:
        C = L.edges_from_json(st['cores'][r['core']])
        e = tuple(map(tuple, r['dropped']))
        e = (e[0], e[1]) if e[0] < e[1] else (e[1], e[0])
        T = [f for f in C if f != e]
        ce, Pc, _ = L.compress(T)
        jobs.append((r['core'], r['drop_index'], Pc, ce, r['new_best_seed'], a.nfev))
    out_fn = os.path.join(L.HERE, f'relax_drops_{a.first}_{min(a.last, a.first + len(src) * a.nparts)}_p{a.part}of{a.nparts}.json')
    rows = []
    t0 = time.time()
    with get_context('spawn').Pool(a.workers, initializer=L.init_worker, initargs=(7.0,)) as pool:
        for o in pool.imap_unordered(job, jobs):
            st7, st11 = o['steps']
            if st11['residual2'] < 1e-20:
                cls = 'realizable'
            elif st11['residual2'] < st7['residual2'] and max(st11['G']['abs_s_over_smax']) > 0.99:
                cls = 'pinned'
            else:
                cls = 'other'
            o['class_at_SMAX11'] = cls
            rows.append(o)
            print(f'[{time.time() - t0:6.0f}s] core {o["core"]} drop {o["drop_index"]}: regen {o["regen_residual2"]:.2e}; '
                  f'SMAX7 {st7["residual2"]:.2e} {[round(v, 4) for v in st7["G"]["abs_s_over_smax"]]}; '
                  f'SMAX11 {st11["residual2"]:.2e} {[round(v, 4) for v in st11["G"]["abs_s_over_smax"]]} -> {cls}', flush=True)
            with open(out_fn, 'w') as f:
                json.dump({'rows': rows, 'done': len(rows), 'todo': len(jobs)}, f, indent=1)
    cnt = {}
    for o in rows:
        cnt[o['class_at_SMAX11']] = cnt.get(o['class_at_SMAX11'], 0) + 1
    print(json.dumps({'tested': len(rows), 'classes': cnt}), flush=True)


if __name__ == '__main__':
    main()
