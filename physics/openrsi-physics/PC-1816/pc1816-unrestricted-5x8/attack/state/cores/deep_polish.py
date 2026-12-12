#!/usr/bin/env python3
"""Deep polishing of the best endpoints of selected cores: does the residual plateau
(positive minimum) or keep falling (possible exact realization, e.g. at the closed 2m edge)?

For each core: the best point of the table and the top pass-1 endpoints are continued in
rounds of `round_nfev` LM evaluations (closed mode); the residual, state and least ray
distance are logged after every round.  Usage:
  python deep_polish.py TAG M core[,core...] [rounds] [round_nfev] [per_core] [workers]
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import region_real as RR  # noqa: E402


def job(args):
    k, P, ce, m, z, rounds, nfev, tag = args
    pb = RR.Problem(P, ce, m, 'closed')
    z = np.asarray(z, float)
    hist = []
    for r in range(rounds):
        c, z, nf = pb.solve(max_nfev=nfev, z0=z)
        d = pb.describe(z, ce)
        hist.append({'round': r + 1, 'residual2': c, 'nfev': int(nf), 's': d['amplitudes_s1_1'],
                     'active': d['active'], 'dmin': d['min_ray_distance_across_settings'],
                     'max_edge_after_polar': d['max_edge_residual_after_polar']})
        if nf < nfev:          # LM stopped on its tolerances: converged
            break
    return k, tag, hist, z.tolist()


if __name__ == '__main__':
    tag, m = sys.argv[1], int(sys.argv[2])
    ks = [int(x) for x in sys.argv[3].split(',')]
    rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    nfev = int(sys.argv[5]) if len(sys.argv) > 5 else 50000
    per = int(sys.argv[6]) if len(sys.argv) > 6 else 3
    workers = int(sys.argv[7]) if len(sys.argv) > 7 else 6
    table = json.load(open(os.path.join(HERE, 'results', f'{tag}_table.json')))
    pass1 = json.load(open(os.path.join(HERE, 'results', f'{tag}_pass1.json')))
    jobs = []
    for k in ks:
        r = table[str(k)]
        ce = [tuple(map(tuple, e)) for e in r['edges_compressed']]
        jobs.append((k, r['P'], ce, m, r['z_best'], rounds, nfev, 'best'))
        for j, z in enumerate(pass1[str(k)]['top'][1:per]):
            jobs.append((k, r['P'], ce, m, z, rounds, nfev, f'top{j+1}'))
    out_f = os.path.join(HERE, 'results', f'{tag}_deep_polish.json')
    out = json.load(open(out_f)) if os.path.exists(out_f) else {}
    t0 = time.time()
    with Pool(workers) as pool:
        for k, lab, hist, z in pool.imap_unordered(job, jobs):
            out.setdefault(str(k), {})[lab] = {'history': hist, 'z_final': z}
            json.dump(out, open(out_f, 'w'), indent=1)
            print(f'[{time.time()-t0:5.0f}s] core {k} {lab}: ' + ' -> '.join(f'{h["residual2"]:.2e}' for h in hist) +
                  f' | s=(1,{hist[-1]["s"][1]:.4f},{hist[-1]["s"][2]:.4f}) {hist[-1]["active"]} dmin {hist[-1]["dmin"]:.1e}',
                  flush=True)
