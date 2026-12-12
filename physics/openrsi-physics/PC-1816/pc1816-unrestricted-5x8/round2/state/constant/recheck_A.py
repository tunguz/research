#!/usr/bin/env python3
"""Track K: re-check of test_bounds.py part A frames whose exact ratio printed as 1 + O(1e-6).

Replays the identical random stream of test_bounds.main() part A (same seed, same calls), keeps the
frames with grid ratio > 0.97 for rules symF/asymF/pdF, and evaluates their exact (meridian) measure at
increasing azimuthal resolution Nphi = 4000, 16000, 64000.  A genuine violation would stay above 1;
a quadrature artefact decays.  Writes results/recheck_A.json.  (NUMERICAL)
"""
import json
import os

import numpy as np

import core as C

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    rng = np.random.default_rng(20261207)
    G = {True: C.sphere_grid(100000, True), False: C.sphere_grid(200000, False)}
    near = []
    for it in range(600):                      # identical to test_bounds.part_A (non-quick)
        u = rng.random()
        s3 = 10 ** rng.uniform(-2.5, -0.6)
        if u < 0.25:
            s2 = 1.0
        elif u < 0.5:
            s2 = 1.0 - rng.uniform(0, 1) * s3
        else:
            s2 = rng.uniform(max(s3, 0.3), 1.0)
        s = np.array([1.0, s2, s3])
        K = int(rng.integers(2, 7))
        V = C.structured_frame(rng.normal(size=5 * K), K, s) if rng.random() < 0.7 else \
            C.filtered_frame(C.random_povm(int(rng.integers(2, 8)), rng), s, 'B')[1]
        for r in C.RULES:
            rat = C.bad_measure(V, G[C.is_hemi(r)], r, s) / C.bound(r, s)
            if rat > 0.97 and r in ('symF', 'asymF', 'pdF'):
                near.append((r, s, V, rat))
    recs = []
    for r, s, V, rat in near:
        ex4 = C.exact_measure(V, r, s, 4000) / C.bound(r, s)
        rec = dict(rule=r, s=list(s), rows=len(V), grid_ratio=rat, exact_4000=ex4)
        if ex4 > 1 - 1e-4:
            rec['exact_16000'] = C.exact_measure(V, r, s, 16000) / C.bound(r, s)
            rec['exact_64000'] = C.exact_measure(V, r, s, 64000) / C.bound(r, s)
        recs.append(rec)
        print(rec, flush=True)
    out = dict(n=len(recs), records=recs,
               max_exact_4000=max(d['exact_4000'] for d in recs),
               max_exact_64000=max((d['exact_64000'] for d in recs if 'exact_64000' in d), default=None))
    json.dump(out, open(os.path.join(HERE, 'results', 'recheck_A.json'), 'w'), indent=1, default=float)
    print('max exact at 4000:', out['max_exact_4000'], ' at 64000:', out['max_exact_64000'])


if __name__ == '__main__':
    main()
