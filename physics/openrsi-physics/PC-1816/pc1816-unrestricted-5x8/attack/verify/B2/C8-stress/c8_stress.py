#!/usr/bin/env python3
"""Adversarial stress test of claim C8 (track B2 numerical consistency checks).

Uses the archived realizer nonmax/real3.py read-only (imported, SMAX set per job in the worker).
Modes
  cores : re-run real3 on selected exact cores at several SMAX values with fresh seeds (and the
          original seeds for reproduction); record best residual^2 and WHERE the best point sits
          (s = SMAX tanh t; 'boundary' = some |tanh t| > 0.999, i.e. G pushed to the SMAX limit).
  drop  : re-run the 47 single-edge deletions that track B2 reported as numerically unrealizable
          (24 starts) with more, fresh starts; same diagnostics.
Everything here is numerical: a residual below real3.TOL = 1e-20 counts as 'realizable'.

usage: c8_stress.py cores|drop [--starts N] [--workers 2] [--smax 7 ...] [--cores 4 5 23] [--seed0 S]
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))   # pc1816-unrestricted-5x8
NONMAX = os.path.join(ROOT, 'nonmax')
B2DIR = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11')
for p in (NONMAX,):
    if p not in sys.path:
        sys.path.insert(0, p)


def init_worker():
    if NONMAX not in sys.path:
        sys.path.insert(0, NONMAX)


def job(args):
    P, edges, seed, smax, max_nfev = args
    import numpy as np
    import real3
    real3.SMAX = float(smax)
    pb = real3.Problem(P, edges)
    try:
        rng = np.random.default_rng(seed)
        z0 = pb.start(rng)
        from scipy.optimize import least_squares
        res = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                            max_nfev=max_nfev)
        z = res.x
        c = 2 * res.cost
        t = z[6 * pb.nvec:6 * pb.nvec + 2]
        th = np.tanh(t)
        s = smax * th
        logs = np.array([0.0, s[0], s[1]])
        spread = float(logs.max() - logs.min())
        return float(c), [float(th[0]), float(th[1])], spread, int(res.nfev)
    except Exception as ex:  # noqa
        return float('inf'), [0.0, 0.0], 0.0, -1


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], max(len(parts), 1)


def run_set(pool, edges, starts, seed0, smax, max_nfev=1000):
    ce, Pc = compress(edges)
    jobs = [(Pc, ce, seed0 + k, smax, max_nfev) for k in range(starts)]
    out = list(pool.imap_unordered(job, jobs))
    out.sort(key=lambda r: r[0])
    best = out[0]
    nreal = sum(1 for r in out if r[0] < 1e-20)
    top = out[:5]
    return {'best_residual2': best[0], 'best_tanh': best[1], 'best_spread_log_g': best[2],
            'best_at_boundary': bool(max(abs(best[1][0]), abs(best[1][1])) > 0.999),
            'best_nfev': best[3], 'n_realized_below_1e-20': nreal, 'starts': starts, 'seed0': seed0,
            'SMAX': smax, 'max_nfev': max_nfev,
            'top5': [{'r2': r[0], 'tanh': r[1], 'spread': r[2], 'nfev': r[3]} for r in top]}


def load_edges(lst):
    out = []
    for u, v in lst:
        u, v = tuple(u), tuple(v)
        out.append((u, v) if u < v else (v, u))
    return sorted(set(out))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['cores', 'drop'])
    ap.add_argument('--starts', type=int, default=64)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--smax', type=float, nargs='+', default=[7.0])
    ap.add_argument('--cores', type=int, nargs='+', default=[4, 5, 23])
    ap.add_argument('--seed0', type=int, default=4_242_000)
    ap.add_argument('--orig', action='store_true', help='also re-run with the track seeds (reproduction)')
    ap.add_argument('--max-nfev', type=int, default=1000)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    from multiprocessing import get_context
    st = json.load(open(os.path.join(B2DIR, 'state_fresh.json')))
    nc = json.load(open(os.path.join(B2DIR, 'numeric_control.json')))
    results = {'mode': a.mode, 'args': vars(a), 'rows': []}
    t0 = time.time()
    with get_context('spawn').Pool(a.workers, initializer=init_worker) as pool:
        if a.mode == 'cores':
            for k in a.cores:
                C = load_edges(st['cores'][k])
                row = {'core': k, 'edges': len(C), 'track_best_residual2': nc['rows'][k]['best_residual2'],
                       'runs': []}
                if a.orig:
                    r = run_set(pool, C, 64, 777_000, 7.0)
                    r['kind'] = 'reproduction (track seeds 777000.., SMAX 7, 64 starts)'
                    row['runs'].append(r)
                    print(f'[{time.time()-t0:5.0f}s] core {k} repro: best {r["best_residual2"]:.3e} '
                          f'boundary {r["best_at_boundary"]} tanh {r["best_tanh"]} spread {r["best_spread_log_g"]:.2f}',
                          flush=True)
                for sm in a.smax:
                    r = run_set(pool, C, a.starts, a.seed0 + 1000 * k, sm, a.max_nfev)
                    r['kind'] = 'fresh seeds'
                    row['runs'].append(r)
                    print(f'[{time.time()-t0:5.0f}s] core {k} SMAX {sm}: best {r["best_residual2"]:.3e} '
                          f'boundary {r["best_at_boundary"]} tanh {r["best_tanh"]} spread {r["best_spread_log_g"]:.2f} '
                          f'realized {r["n_realized_below_1e-20"]}/{a.starts}', flush=True)
                results['rows'].append(row)
                json.dump(results, open(a.out, 'w'), indent=1)
        else:
            cases = []
            for row in nc['rows']:
                for d in row['drop_one']:
                    if not d['realizable']:
                        cases.append((row['core'], d['dropped'], d['best_residual2']))
            print(f'{len(cases)} drop-one cases reported unrealizable', flush=True)
            for n, (k, dropped, r_track) in enumerate(cases):
                C = load_edges(st['cores'][k])
                de = load_edges([dropped])[0]
                assert de in C, (k, dropped)
                T = [e for e in C if e != de]
                rec = {'core': k, 'dropped': dropped, 'track_best_residual2_24starts': r_track, 'runs': []}
                if a.orig:
                    r = run_set(pool, T, 24, 778_000, 7.0)
                    r['kind'] = 'reproduction (track seeds 778000.., 24 starts)'
                    rec['runs'].append(r)
                for sm in a.smax:
                    r = run_set(pool, T, a.starts, a.seed0 + 1000 * n, sm, a.max_nfev)
                    r['kind'] = 'fresh seeds'
                    rec['runs'].append(r)
                results['rows'].append(rec)
                msg = ' | '.join(f'{r["kind"][:5]} S{r["SMAX"]:g}: {r["best_residual2"]:.2e} '
                                 f'bd={int(r["best_at_boundary"])} sp={r["best_spread_log_g"]:.1f} '
                                 f'real={r["n_realized_below_1e-20"]}' for r in rec['runs'])
                print(f'[{time.time()-t0:5.0f}s] case {n} core {k} drop {dropped} (track {r_track:.2e}): {msg}',
                      flush=True)
                json.dump(results, open(a.out, 'w'), indent=1)
    results['seconds'] = round(time.time() - t0, 1)
    json.dump(results, open(a.out, 'w'), indent=1)
    print('done', results['seconds'], flush=True)


if __name__ == '__main__':
    main()
