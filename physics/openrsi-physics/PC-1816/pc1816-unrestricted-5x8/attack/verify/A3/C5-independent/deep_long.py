#!/usr/bin/env python3
"""Long warm-start polish (exact-unitary solver) recording f and the state every 10k iterations.
Usage: python -B deep_long.py STATE.json OUT.json CORE [CORE ...]"""
import json, sys, time
from multiprocessing import get_context
import numpy as np
from recount import compress, region_closed


def work(args):
    from mlm import Core
    k, ce, P, z = args
    core = Core(ce, P, 13)
    z = np.array(z, float); nv = 3 * P
    V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
    U = []
    for x in range(P):
        W, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T); U.append(W @ Vh)
    U = np.array(U)
    s2, s3 = region_closed(z[6 * nv:])
    p = max(s3, core.c); L = max(1 - p, p); w = 0.0 if L >= 1 else min(max((s2 - L) / (1 - L), 0.0), 1.0)
    traj = [(0, core.cost(U, p, w), core.info(p, w))]
    t0 = time.time()
    for blk in range(10):
        f, U, p, w, nit = core.solve(U, p, w, iters=10000, stall=10**9)
        inf = core.info(p, w)
        traj.append(((blk + 1) * 10000, f, {kk: (float(v) if not isinstance(v, list) else v) for kk, v in inf.items()}))
        if time.time() - t0 > 150:
            break
    return {'core': k, 'traj': [(a, b, {kk: (float(v) if not isinstance(v, list) else v) for kk, v in c.items()}) for a, b, c in traj]}


if __name__ == '__main__':
    st = json.load(open(sys.argv[1]))
    jobs = []
    for k in map(int, sys.argv[3:]):
        ce, P = compress(st['cores'][k]); jobs.append((k, ce, P, st['core_info'][k]['z_best']))
    out = []
    with get_context('spawn').Pool(2) as pool:
        for r in pool.imap_unordered(work, jobs):
            out.append(r)
            for it, f, inf in r['traj']:
                print(r['core'], it, '%.3e' % f, inf['active'], 's2=%.6f s3=%.6f tri=%.2e' % (inf['s2'], inf['s3'], inf['triangle_slack']), flush=True)
            json.dump(out, open(sys.argv[2], 'w'), indent=1)
