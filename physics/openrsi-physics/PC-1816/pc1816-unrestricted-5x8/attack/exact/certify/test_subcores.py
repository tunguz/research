#!/usr/bin/env python3
"""Soundness control: proper subgraphs of the saved cores must NOT be certified.

Each saved core is minimal for the numerical realizer (deleting any edge gave a
numerically realizable graph).  For every certified core we delete one edge at a
time and (1) re-run the numerical realizer of nonmax/real3.py with a few starts,
(2) run the exact engine.  A certificate for a graph that the realizer solves to
residual < 1e-20 would expose a bug.

usage: test_subcores.py STATE_JSON P TAG [--cores i,j,...] [--starts 8] [--max-D 6] [--budget 60]
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'nonmax'))
sys.path.insert(0, HERE)
sys.path.insert(0, NONMAX)


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], len(parts)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('P', type=int)
    ap.add_argument('tag')
    ap.add_argument('--cores', default='')
    ap.add_argument('--starts', type=int, default=8)
    ap.add_argument('--max-D', type=int, default=6)
    ap.add_argument('--budget', type=float, default=60.0)
    a = ap.parse_args()
    import numpy as np  # noqa: F401
    import real3 as R3
    import exact_engine as E
    cores = json.load(open(a.state))['cores']
    idx = [int(x) for x in a.cores.split(',') if x]
    out = []
    for k in idx:
        core = [tuple(map(tuple, e)) for e in cores[k]]
        for drop in range(len(core)):
            sub = core[:drop] + core[drop + 1:]
            ce, Pc = compress(sub)
            best = float('inf')
            for s in range(a.starts):
                try:
                    c, _ = R3.Problem(Pc, ce).solve(s, max_nfev=3000)
                except Exception:
                    c = float('inf')
                best = min(best, c)
                if best < 1e-20:
                    break
            t0 = time.time()
            cert = E.certify(a.P, sub, max_D=a.max_D, budget=a.budget)
            rec = {'core': k, 'dropped_edge': drop, 'realizer_residual2': float(best),
                   'numerically_realizable': bool(best < 1e-20), 'certified': cert is not None,
                   'engine_seconds': round(time.time() - t0, 1)}
            out.append(rec)
            print(json.dumps(rec), flush=True)
    bad = [r for r in out if r['certified'] and r['numerically_realizable']]
    print(json.dumps({'subgraphs': len(out), 'certified': sum(r['certified'] for r in out),
                      'numerically_realizable': sum(r['numerically_realizable'] for r in out),
                      'certified_but_realizable': bad}))


if __name__ == '__main__':
    main()
