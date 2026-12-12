#!/usr/bin/env python3
"""C8 stress test, part 7: long LM continuations at a relaxed bound, recorded in chunks, for the full exact
core 4 (least residual of the track) and for the remainders that relax_drops classified 'other'.
If the residual keeps falling only while |s| grows (residual^2 ~ C exp(-alpha |s|)), the near-solutions run off
to a degenerate state; if the residual collapses (<1e-26) with s settling at finite values, the graph is
realizable at a valid state.

usage: PYTHONDONTWRITEBYTECODE=1 python valley.py [--smax 15] [--chunks 8] [--chunk-nfev 2500]
"""
import argparse
import glob
import json
import os
import time

import numpy as np

import c8lib as L


def run(args):
    label, Pc, ce, z0, smax0, smax, chunks, nfev = args
    z = np.array(z0, dtype=float)
    cur = smax0
    traj = []
    for c in range(chunks):
        r, z = L.continue_from((Pc, ce, z, cur, smax, nfev))
        cur = smax
        g = L.gparams(z, smax)
        traj.append({'nfev_total': (c + 1) * nfev, 'residual2': r, 's': g['s'], 'abs_s_over_smax': g['abs_s_over_smax'],
                     'log_eig_ratio': g['log_eig_ratio']})
    return label, traj


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--smax', type=float, default=15.0)
    ap.add_argument('--chunks', type=int, default=8)
    ap.add_argument('--chunk-nfev', type=int, default=2500)
    ap.add_argument('--workers', type=int, default=1)
    a = ap.parse_args()
    from multiprocessing import get_context
    st = json.load(open(os.path.join(L.B2, 'state_fresh.json')))
    rc = json.load(open(os.path.join(L.HERE, 'rerun_cores.json')))
    jobs = []
    C = L.edges_from_json(st['cores'][4])
    ce, Pc, _ = L.compress(C)
    jobs.append(('core 4 (full)', Pc, ce, rc['rows'][4]['z_best'], 7.0, a.smax, a.chunks, a.chunk_nfev))
    rel = []
    for fn in glob.glob(os.path.join(L.HERE, 'relax_drops_*.json')):
        rel += json.load(open(fn))['rows']
    others = [r for r in rel if r['class_at_SMAX11'] == 'other']
    with get_context('spawn').Pool(a.workers, initializer=L.init_worker, initargs=(7.0,)) as pool:
        for r in others:
            Cc = L.edges_from_json(st['cores'][r['core']])
            d = None
            ref = json.load(open(os.path.join(L.B2, 'numeric_control.json')))
            d = ref['rows'][r['core']]['drop_one'][r['drop_index']]['dropped']
            e = tuple(map(tuple, d))
            e = (e[0], e[1]) if e[0] < e[1] else (e[1], e[0])
            T = [f for f in Cc if f != e]
            ce2, Pc2, _ = L.compress(T)
            _, c0, z0 = pool.apply(L.one_seed, ((Pc2, ce2, r['seed'], 7.0, 1000),))
            jobs.append((f'core {r["core"]} drop {r["drop_index"]}', Pc2, ce2, list(z0), 7.0, a.smax, a.chunks, a.chunk_nfev))
        out = []
        t0 = time.time()
        for label, traj in pool.imap_unordered(run, jobs):
            out.append({'label': label, 'SMAX': a.smax, 'trajectory': traj})
            print(f'[{time.time() - t0:5.0f}s] {label}: ' + '; '.join(
                f'{t["residual2"]:.1e}@|s|max={max(abs(x) for x in t["s"]):.2f}' for t in traj), flush=True)
            with open(os.path.join(L.HERE, f'valley_smax{a.smax:g}.json'), 'w') as f:
                json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
