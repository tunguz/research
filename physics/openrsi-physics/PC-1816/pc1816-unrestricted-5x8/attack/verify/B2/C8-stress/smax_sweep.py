#!/usr/bin/env python3
"""C8 stress test, part 6: is real3's verdict on the exact cores stable under the conditioning bound?
Runs the unmodified real3 start procedure (64 starts, seed0 = 777000, max_nfev = 1000) on chosen exact cores
at larger SMAX and reports the best residual^2, the number of starts below real3.TOL = 1e-20 (which real3.test
would call 'realizable'), and where the best point sits (|s|/SMAX near 1 = pinned at the bound).
An exactly certified core can have no realization at any positive-definite G, so any start below TOL here is a
false positive of the TOL criterion caused by extreme conditioning.

usage: PYTHONDONTWRITEBYTECODE=1 python smax_sweep.py --cores 14 19 4 --smax 11 [--workers 1]
"""
import argparse
import json
import os
import time

import c8lib as L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cores', type=int, nargs='+', default=[14, 19, 4])
    ap.add_argument('--smax', type=float, nargs='+', default=[11.0])
    ap.add_argument('--starts', type=int, default=64)
    ap.add_argument('--workers', type=int, default=1)
    a = ap.parse_args()
    from multiprocessing import get_context
    st = json.load(open(os.path.join(L.B2, 'state_fresh.json')))
    out_fn = os.path.join(L.HERE, 'smax_sweep.json')
    rows = json.load(open(out_fn))['rows'] if os.path.exists(out_fn) else []
    t0 = time.time()
    with get_context('spawn').Pool(a.workers, initializer=L.init_worker, initargs=(7.0,)) as pool:
        for smax in a.smax:
            for k in a.cores:
                C = L.edges_from_json(st['cores'][k])
                ce, Pc, _ = L.compress(C)
                jobs = [(Pc, ce, 777_000 + j, smax, 1000) for j in range(a.starts)]
                res = sorted(pool.imap_unordered(L.one_seed, jobs), key=lambda r: r[1])
                seed, c, z = res[0]
                row = {'core': k, 'SMAX': smax, 'starts': a.starts, 'best_residual2': c, 'best_seed': seed,
                       'starts_below_TOL_1e-20': int(sum(r[1] < 1e-20 for r in res)),
                       'G_best': L.gparams(z, smax)}
                rows.append(row)
                print(f'[{time.time() - t0:5.0f}s] core {k} SMAX {smax}: best {c:.2e}, below TOL {row["starts_below_TOL_1e-20"]}/{a.starts}, '
                      f'|s|/SMAX={[round(v, 4) for v in row["G_best"]["abs_s_over_smax"]]}', flush=True)
                with open(out_fn, 'w') as f:
                    json.dump({'rows': rows}, f, indent=1)


if __name__ == '__main__':
    main()
