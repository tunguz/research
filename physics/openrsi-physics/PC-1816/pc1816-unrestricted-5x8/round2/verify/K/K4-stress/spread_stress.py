#!/usr/bin/env python3
"""K4-stress step 6: hardest natural multi-input configurations for the selection just outside T3/T4/T5:
at s1 = s2 (U(2) symmetry) put the high party's inputs on TIGHT single-input frames (two-outcome frames
whose bad sets are zones of measure exactly the bound) with zone normals spread evenly on the equator
(the part-D covering pattern), at s3 = s1/(k(1+slack)) (asymF/pdF: T4/T5) or s3 = 2 s1/(m(1+slack))
(symF: T3, all m inputs at theta = 1/2).  Also unequal q splits (asymmetric zones) and random tilts.
The selection must succeed (the union bound is < 1); we record the good-set measure on a fine grid.
NUMERICAL.  Writes results/spread_stress.json.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import core as C
import indep as I
import multi_stress as M


def main():
    rng = np.random.default_rng(99)
    recs = []
    for rule in ('asymF', 'pdF', 'symF'):
        for k in (2, 3, 4, 5, 6, 7, 9, 13):
            for slack in (1e-4, 1e-2):
                for split in ('equal', 'unequal', 'tilted'):
                    nhigh = k
                    s3 = (2 if rule == 'symF' else 1) / (k * (1 + slack))
                    if s3 > 1:
                        continue
                    s = np.array([1.0, 1.0, s3])
                    frames, parties = [], []
                    for j in range(nhigh):
                        a = j * np.pi / nhigh
                        u = np.array([np.cos(a), np.sin(a), 0.0])
                        if split == 'tilted':
                            u = u + 0.3 * rng.normal(size=3)
                            u /= np.linalg.norm(u)
                        q1 = s3 / 2 if split == 'equal' else rng.uniform(0, s3)
                        V = C.frame_from_data([(1.0, u, q1), (1.0, -u, s3 - q1)], s)
                        bd = I.bound(rule, s)
                        mq = I.measure_quad(V, rule, s)[0]
                        assert abs(mq / bd - 1) < 1e-9, (rule, k, split, mq / bd)      # each frame is tight
                        frames.append(V)
                        parties.append(('A', True))
                    nlow = 0 if rule == 'symF' else int(rng.integers(k, k + 4))   # low party has >= k inputs
                    for _ in range(nlow):
                        frames.append(M.rotate(C.filtered_frame(C.random_povm(int(rng.integers(2, 6)), rng), s, 'B')[1], s, rng))
                        parties.append(('B', False))
                    if rule == 'symF':
                        # T3: all m inputs high; Bob's inputs are also tight zone frames (spread, offset)
                        nB = k // 2
                        frames_A = frames[:k - nB]
                        frames = frames_A + [M.rotate(f, s, rng) if split == 'tilted' else f for f in frames[k - nB:]]
                        parties = [('A', True)] * (k - nB) + [('B', True)] * nB
                        nX = k - nB
                    else:
                        nX = k
                    res = M.select(frames, parties, rule, s, nX, 600000 if not I.hemi(rule) else 300000, rng)
                    res.update(rule=rule, k=k, slack=slack, split=split, s=list(s),
                               union_bound=nhigh * I.bound(rule, s),
                               good_fraction=res['n_good'] / (600000 if not I.hemi(rule) else 300000))
                    recs.append(res)
                    print('SPREAD', rule, 'k=%d slack=%g %s union=%.6f success=%s good_frac=%.4g minborn=%s' %
                          (k, slack, split, res['union_bound'], res['success'], res['good_fraction'], res.get('min_born')), flush=True)
    out = dict(records=recs, n=len(recs), all_succeeded=all(r['success'] for r in recs),
               min_good_fraction=min(r['good_fraction'] for r in recs),
               min_born=min(r['min_born'] for r in recs if r['success']))
    print('SPREAD_SUMMARY', {k: v for k, v in out.items() if k != 'records'}, flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'spread_stress.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
