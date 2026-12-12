#!/usr/bin/env python3
"""Numerical probe (descriptive only) of the three archived 4x11 cores that track B1 could not
certify (nonmax/results/cegar_P4B11_state.json cores 16, 21, 22): least squared residual of
nonmax/real3.py at SMAX = 5, 7, 9 (Schmidt-probability ratios up to e^10, e^14, e^18).
None of them is used by track B2.

usage: probe_uncertified_archived.py [--starts 48] [--workers 3]
"""
import argparse
import json
import os
import time

import b2util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--starts', type=int, default=48)
    ap.add_argument('--workers', type=int, default=3)
    a = ap.parse_args()
    from multiprocessing import get_context
    import cegar as CG
    import real3 as R3
    import exact_engine as E
    st = json.load(open(os.path.join(U.NONMAX, 'results', 'cegar_P4B11_state.json')))
    out = []
    t0 = time.time()
    for smax in (5.0, 7.0, 9.0):
        R3.SMAX = smax
        with get_context('spawn').Pool(a.workers, initializer=U.init_worker, initargs=(smax,)) as pool:
            for k in (16, 21, 22):
                C = U.edges_from_json(st['cores'][k])
                ce, Pc, _ = CG.compress(C)
                ok, c, z = R3.test(ce, Pc, pool, a.starts, seed0=31_000)
                comb = E.certify_combinatorial(4, C, False)[0] is not None
                combd = E.certify_combinatorial(4, C, True)[0] is not None
                out.append({'core': k, 'edges': len(C), 'SMAX': smax, 'realizable': bool(ok), 'best_residual2': float(c),
                            'combinatorial': comb, 'combinatorial_distinct_rays': combd})
                print(f'[{time.time() - t0:5.0f}s] core {k} ({len(C)} edges) SMAX {smax}: realizable {ok}, '
                      f'residual^2 {c:.2e}; combinatorial {comb}, with distinct rays {combd}', flush=True)
    with open(os.path.join(U.HERE, 'probe_uncertified_archived.json'), 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
