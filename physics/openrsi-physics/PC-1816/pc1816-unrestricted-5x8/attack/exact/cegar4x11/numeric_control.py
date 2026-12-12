#!/usr/bin/env python3
"""Negative control for the exact cores of track B2 (numerical; can only expose bugs).

An exactly certified core must NOT be numerically realizable.  For each core in STATE_JSON this
runs nonmax/real3.py (SMAX = 7, i.e. Schmidt-probability ratios up to e^14) with many LM starts
and records the least squared residual; a residual below real3.TOL would contradict the
certificate.  As a sensitivity check it also drops each edge in turn and records whether the
remainder is numerically realizable (minimality of the combinatorial core is NOT implied by
the certificate; the result is only descriptive).

usage: numeric_control.py STATE_JSON [--starts 64] [--workers 3] [--drop]
"""
import argparse
import json
import os
import time

import b2util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--starts', type=int, default=64)
    ap.add_argument('--workers', type=int, default=3)
    ap.add_argument('--drop', action='store_true')
    ap.add_argument('--out', default=os.path.join(U.HERE, 'numeric_control.json'))
    a = ap.parse_args()
    from multiprocessing import get_context
    import cegar as CG
    import real3 as R3
    U.set_parent_smax()
    st = json.load(open(a.state))
    rows = []
    t0 = time.time()
    with get_context('spawn').Pool(a.workers, initializer=U.init_worker, initargs=(U.SMAX_NUM,)) as pool:
        for k, C in enumerate(st['cores']):
            C = U.edges_from_json(C)
            ce, Pc, _ = CG.compress(C)
            ok, c, z = R3.test(ce, Pc, pool, a.starts, seed0=777_000)
            row = {'core': k, 'edges': len(C), 'realizable': bool(ok), 'best_residual2': float(c)}
            if a.drop:
                dr = []
                for e in C:
                    T = [f for f in C if f != e]
                    ce2, Pc2, _ = CG.compress(T)
                    ok2, c2, _ = R3.test(ce2, Pc2, pool, 24, seed0=778_000)
                    dr.append({'dropped': [list(e[0]), list(e[1])], 'realizable': bool(ok2),
                               'best_residual2': float(c2)})
                row['drop_one'] = dr
                row['drop_one_realizable'] = sum(d['realizable'] for d in dr)
            rows.append(row)
            print(f'[{time.time() - t0:6.0f}s] core {k}: {len(C)} edges, realizable {ok}, best residual^2 {c:.2e}'
                  + (f', drop-one realizable {row["drop_one_realizable"]}/{len(C)}' if a.drop else ''), flush=True)
            with open(a.out, 'w') as f:
                json.dump({'SMAX': U.SMAX_NUM, 'starts': a.starts, 'tol': R3.TOL, 'rows': rows}, f, indent=1)
    bad = [r['core'] for r in rows if r['realizable']]
    print(json.dumps({'cores': len(rows), 'numerically_realizable_cores': bad}), flush=True)


if __name__ == '__main__':
    main()
