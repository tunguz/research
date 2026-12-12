#!/usr/bin/env python3
"""Spot-check pool_wtest 'meetsW = False' decisions for closed >= 600 orbits whose uniform
weight exceeds 1 (these are the ones whose omission from the pool could matter):
the 25 heaviest plus a random sample, distance formulation of undecided_wa.py with SCS.
Usage: spot_false.py out.json n_random seed"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_pool_cert as IP  # noqa: E402
import undecided_wa as UW  # noqa: E402
from fl_common import Setup, NW, bool_to_bits  # noqa: E402

LAND = IP.LAND


def main():
    out, nrand, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    S = Setup()
    A = json.load(open(os.path.join(LAND, 'w_map.jsonl.active.json')))
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    y = IP.load_weights()
    yi = np.array([int(v * 2088) for v in y], dtype=np.int64)
    M = np.unpackbits(packed, axis=1)[:, :NW].astype(np.int64)
    cw = M @ yi
    wt = {}
    for line in open(os.path.join(LAND, 'pool600_wtest.jsonl')):
        r = json.loads(line)
        wt[r['i']] = r
    cand = [i for i in range(len(sizes)) if wt[i].get('meetsW') is False and cw[i] > 2088]
    # skip those rejected by the rank test (exact: generators do not span C^3)
    cand_sdp = [i for i in cand if wt[i].get('why') != 'rank<3']
    heavy = sorted(cand_sdp, key=lambda i: -cw[i])[:25]
    rng = np.random.default_rng(seed)
    rest = [i for i in cand_sdp if i not in set(heavy)]
    rnd = list(rng.choice(rest, size=min(nrand, len(rest)), replace=False))
    res = {'n_false_weight_gt1': len(cand), 'n_false_weight_gt1_rank_lt3': len(cand) - len(cand_sdp), 'checked': []}
    for kind, lst in (('heaviest', heavy), ('random', rnd)):
        for i in lst:
            i = int(i)
            T = bool_to_bits(np.unpackbits(packed[i])[:NW].astype(bool))
            E = S.elig(T)
            r = UW.solve_dist(S, E, A, 'SCS')
            rec = {'kind': kind, 'i': i, 'size': int(sizes[i]), 'weight_x2088': int(cw[i]), 'dist': r.get('dist'),
                   'status': r.get('status')}
            res['checked'].append(rec)
            print(json.dumps(rec), flush=True)
            json.dump(res, open(out, 'w'), indent=1)
    ds = [c['dist'] for c in res['checked'] if c['dist'] is not None]
    res['min_dist'] = min(ds) if ds else None
    res['n_checked'] = len(res['checked'])
    json.dump(res, open(out, 'w'), indent=1)
    print('min dist', res['min_dist'])


if __name__ == '__main__':
    main()
