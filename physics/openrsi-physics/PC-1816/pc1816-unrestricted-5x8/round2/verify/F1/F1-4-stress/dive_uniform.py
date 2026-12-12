#!/usr/bin/env python3
"""Adversarial pricing with the fixed uniform weights y (total 7): at each landscape point G
(pts_landscape2.json, 43 points) and at I/3, search for a closed word set feasible at G with
y-weight > 1 (such a set would let an enlarged pool beat the LP value 7):
greedy closure dives (cg_point.greedy_dives, many randomised dives) followed by the
best-first B&B cg_point.price with a node budget (exact when it reports exact=True).
Numerical (Clarabel cone tests).  Usage: dive_uniform.py out.json ndives budget [labels]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_pool_cert as IP  # noqa: E402
sys.path.insert(0, IP.LAND)
from fl_common import Setup, FastCone, NW, popcount  # noqa: E402
import cg_point as CG  # noqa: E402


def main():
    out, ndives, budget = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    only = set(sys.argv[4].split(',')) if len(sys.argv) > 4 else None
    S = Setup()
    y = IP.load_weights()
    mu = np.array([float(v) for v in y])
    pts = json.load(open(os.path.join(IP.LAND, 'pts_landscape2.json')))
    pts = [{'label': 'I3', 'G': [[[1 / 3, 0], [0, 0], [0, 0]], [[0, 0], [1 / 3, 0], [0, 0]], [[0, 0], [0, 0], [1 / 3, 0]]]}] + pts
    if only:
        pts = [p for p in pts if p['label'] in only]
    res = []
    if os.path.exists(out):
        res = json.load(open(out))
    done = set(r['label'] for r in res)
    for p in pts:
        if p['label'] in done:
            continue
        G = np.array([[complex(*z) for z in row] for row in p['G']])
        G = G / np.trace(G).real
        fc = FastCone(S, 3 * G)
        t0 = time.time()
        unexc = sum(1 for w in range(NW) if not fc.feasible(S.elig_word[w]))
        rec = {'label': p['label'], 'eig': np.linalg.eigvalsh(G).tolist(), 'unexcludable_words': unexc}
        rng = np.random.default_rng(11)
        hb, found = CG.greedy_dives(S, mu, fc, ndives=ndives, rng=rng, thr=1.0)
        rec['dive_best'] = hb
        rec['dive_found_gt1'] = len(found)
        best, found2, U, nodes, exact = CG.price(S, mu, fc, budget, want=5, thr=1.0)
        rec.update({'bb_best': best, 'bb_upper': U, 'bb_nodes': nodes, 'bb_exact': exact, 'bb_found_gt1': len(found2)})
        if found or found2:
            allf = dict(found)
            allf.update(found2)
            rec['violations'] = [{'gens': S.gen_list(E), 'size': popcount(S.closure(E)), 'weight': wv} for E, wv in list(allf.items())[:10]]
        rec['t'] = round(time.time() - t0, 1)
        rec['nsdp'] = fc.nsdp
        res.append(rec)
        print(json.dumps(rec), flush=True)
        json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
