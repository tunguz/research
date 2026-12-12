#!/usr/bin/env python3
"""C6-coverage positive control 3: power of the track's numerical realizability test (creal2.test,
12 LM starts, SMAX 7, TOL 1e-20) on patterns KNOWN to be realizable: TRUE patterns (E, C) of random
generic-K configurations from positive_generic.build_config, restricted to sizes like the open
candidates (12 <= |E| <= 20, 1 <= |C| <= 3).  NUMERICAL.
usage: creal_positive.py OUT.json --n 30 --seed 5"""
import itertools
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, T)
sys.path.insert(0, HERE)
import creal2  # noqa: E402
import positive_generic as PG  # noqa: E402
import cmodel as M  # noqa: E402


def main():
    out_fn = sys.argv[1]
    n = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 30
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 5
    rng = np.random.default_rng(seed)
    P = 5
    V = M.verts(P)
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    rows = []
    t0 = time.time()
    while len(rows) < n:
        out = PG.build_config(rng, P)
        if out is None:
            continue
        K, X = out
        E, C = [], []
        border = False
        for (u, v) in cross:
            a, b = X[u], X[v]
            cs = abs(a.conj() @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
            if 1 - cs ** 2 < 1e-12:
                C.append((u, v))
            elif cs < 1e-9:
                E.append((u, v))
            elif cs < 1e-6 or (1 - cs ** 2) < 1e-8:
                border = True
        if border or not (12 <= len(E) <= 20 and 1 <= len(C) <= 3):
            continue
        w = np.linalg.eigvalsh(K)
        ts = time.time()
        ok, c, z, pb = creal2.test(P, E, C, starts=12, seed0=4242 + len(rows) * 100)
        r = {'E': len(E), 'C': len(C), 'K_ratio': float(w.max() / w.min()), 'realizable_found': bool(ok),
             'res2': float(c), 'seconds': round(time.time() - ts, 1)}
        rows.append(r)
        print(json.dumps(r), flush=True)
        json.dump({'rows': rows}, open(out_fn, 'w'), indent=1)
    found = sum(r['realizable_found'] for r in rows)
    summ = {'n': len(rows), 'found_realizable': found, 'rate': found / len(rows),
            'res2_of_missed': sorted(r['res2'] for r in rows if not r['realizable_found']),
            'elapsed': round(time.time() - t0, 1)}
    json.dump({'rows': rows, 'summary': summ}, open(out_fn, 'w'), indent=1)
    print(json.dumps(summ), flush=True)


if __name__ == '__main__':
    main()
