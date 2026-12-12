#!/usr/bin/env python3
"""C6-coverage positive control 4: power of creal2.test (12 starts, SMAX 7, TOL 1e-20) on RIGID realizable
patterns: TRUE patterns of 5 Peres-33 triads at diagonal K (I, diag(1,1,3), diag(1,2,5), diag(1,3,3)),
restricted to 12 <= |E| <= 20 and 1 <= |C| <= 3 (the sizes of the open candidates), random sample.
NUMERICAL.  usage: creal_positive_peres.py OUT.json --n 24 --seed 7 [--part k --nparts n]"""
import itertools
import json
import os
import random
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, T)
sys.path.insert(0, HERE)
import creal2  # noqa: E402
import positive_control as PCt  # noqa: E402
import cmodel as M  # noqa: E402


def main():
    out_fn = sys.argv[1]
    n = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 24
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 7
    rng = random.Random(seed)
    vecs = PCt.peres33()
    G = np.array([[abs(a @ b) < 1e-9 for b in vecs] for a in vecs])
    triads = [t for t in itertools.combinations(range(len(vecs)), 3) if G[t[0], t[1]] and G[t[0], t[2]] and G[t[1], t[2]]]
    Ks = [np.array([1.0, 1.0, 1.0]), np.array([1.0, 1.0, 3.0]), np.array([1.0, 2.0, 5.0]), np.array([1.0, 3.0, 3.0])]
    P = 5
    V = M.verts(P)
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    pool = []
    for ki, Kd in enumerate(Ks):
        for S in itertools.combinations(range(len(triads)), 5):
            ray = {(x, i): triads[S[x]][i] for x in range(P) for i in range(3)}
            E, C = [], []
            for (u, v) in cross:
                if ray[u] == ray[v]:
                    C.append((u, v))
                elif abs(np.sum(vecs[ray[u]] * vecs[ray[v]] / Kd)) < 1e-9:
                    E.append((u, v))
            if 12 <= len(E) <= 20 and 1 <= len(C) <= 3:
                pool.append((ki, S, E, C))
    rng.shuffle(pool)
    rows = []
    t0 = time.time()
    per_K = {}
    for ki, S, E, C in pool:
        if per_K.get(ki, 0) >= (n + 3) // 4:
            continue
        per_K[ki] = per_K.get(ki, 0) + 1
        ts = time.time()
        ok, c, z, pb = creal2.test(P, E, C, starts=12, seed0=999 + 100 * len(rows))
        r = {'K': Ks[ki].tolist(), 'triads': list(S), 'E': len(E), 'C': len(C), 'realizable_found': bool(ok),
             'res2': float(c), 'seconds': round(time.time() - ts, 1)}
        rows.append(r)
        print(json.dumps(r), flush=True)
        json.dump({'rows': rows, 'pool_size': len(pool)}, open(out_fn, 'w'), indent=1)
        if len(rows) >= n:
            break
    found = sum(r['realizable_found'] for r in rows)
    summ = {'n': len(rows), 'pool_size': len(pool), 'found_realizable': found, 'rate': found / max(1, len(rows)),
            'missed': [r for r in rows if not r['realizable_found']], 'elapsed': round(time.time() - t0, 1)}
    json.dump({'rows': rows, 'summary': summ}, open(out_fn, 'w'), indent=1)
    print(json.dumps(summ), flush=True)


if __name__ == '__main__':
    main()
