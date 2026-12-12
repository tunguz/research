#!/usr/bin/env python3
"""Calibration of expansion_probe.py: never refutes a numerically realized configuration, every adopted
fact holds numerically; strength on B1's algebraic certificates (informational).  Writes test_expansion.json."""
import glob
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from expansion_probe import Prober  # noqa: E402
from test_closure import random_config, graph_of, mpow, CERTS  # noqa: E402


def main():
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    rng = np.random.default_rng(7)
    out = {'W': W, 'realized': {'runs': 0, 'false_refutations': 0, 'false_adopted_facts': 0, 'adopted_total': 0}}
    t0 = time.time()
    while time.time() - t0 < 240:
        P = int(rng.choice([3, 4, 5]))
        K, vecs = random_config(rng, P)
        edges, coinc = graph_of(vecs)
        distinct = not coinc
        r = Prober(P, edges, distinct, W).run(depth=1, time_cap=60)
        out['realized']['runs'] += 1
        if r['refuted']:
            out['realized']['false_refutations'] += 1
            continue
        for u, v, m in r['adopted']:
            a, b = vecs[tuple(u)], vecs[tuple(v)]
            val = abs(a.conj() @ mpow(K, m) @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
            out['realized']['adopted_total'] += 1
            if val > 1e-6:
                out['realized']['false_adopted_facts'] += 1
    print('realized', out['realized'], flush=True)
    alg = {'total': 0, 'refuted': [], 'time': 0}
    t1 = time.time()
    for fn in sorted(glob.glob(os.path.join(CERTS, '*.json'))):
        d = json.load(open(fn))
        if d['method'] != 'algebraic':
            continue
        alg['total'] += 1
        edges = [(tuple(u), tuple(v)) for u, v in d['edges']]
        r = Prober(d['P'], edges, False, W).run(depth=1, time_cap=30)
        if r['refuted']:
            alg['refuted'].append(os.path.basename(fn))
        if time.time() - t1 > 240:
            alg['stopped_early_after'] = alg['total']
            break
    alg['time'] = round(time.time() - t1, 1)
    out['b1_algebraic'] = alg
    print('b1_algebraic', alg, flush=True)
    json.dump(out, open(os.path.join(HERE, 'test_expansion.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
