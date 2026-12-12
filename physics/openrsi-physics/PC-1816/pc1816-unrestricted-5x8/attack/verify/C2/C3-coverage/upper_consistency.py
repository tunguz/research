#!/usr/bin/env python3
"""Consistency check of the claimed POVM lower bounds against explicit upper
bounds: every realizable projective Bob basis is a POVM, so the fractional
POVM cover (and its lower bounds) can never exceed the fractional cover by
realizable projective bases, nor the minimum realizable projective cover.
For the five non-dead E57 orbits of claim C3 (and the Cabello control) we
compute: conservative projective LP (all free triples, a LOWER estimate of
the projective LP), realizable projective LP, and the MILP minimum
realizable projective cover (if any).  Numerical (HiGHS, free-basis
realizability by search/evaluator.free_basis)."""
import json
import os
import sys

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))
from common import alice_from, Config, projective_masks, lp_cover_bound, milp_min_cover, maximal_masks  # noqa


def main():
    cfgs = [[0, 10, 11, 12, 13], [0, 10, 11, 12, 14], [0, 1, 10, 12, 14], [0, 10, 11, 12, 16], [1, 10, 13, 16, 19],
            [0, 10, 13, 18, 21]]
    claimed = {(0, 10, 11, 12, 13): 9.5, (0, 10, 11, 12, 14): 10.0, (0, 1, 10, 12, 14): 12.0,
               (0, 10, 11, 12, 16): 16.0, (1, 10, 13, 16, 19): 16.0, (0, 10, 13, 18, 21): 9.0}
    out = []
    for idx in cfgs:
        C = Config(alice_from('e57', idx))
        nb = len(C.words)
        cons = C.candidate_masks(include_free=True)
        real, st = projective_masks(C, realizable=True)
        allc = 0
        for m in cons:
            allc |= m
        allr = 0
        for m in real:
            allr |= m
        full = (1 << nb) - 1
        rec = {'idx': idx, 'claimed_lb': claimed[tuple(idx)], 'words': nb,
               'conservative_masks': len(cons), 'realizable_masks': len(real), 'free_stats': st,
               'conservative_covers_all_words': allc == full, 'realizable_covers_all_words': allr == full}
        rec['lp_conservative'] = lp_cover_bound(maximal_masks(list(cons)), nb) if allc == full else None
        if allr == full:
            rec['lp_realizable'] = lp_cover_bound(maximal_masks(list(real)), nb)
            k = milp_min_cover(maximal_masks(list(real)), nb, time_limit=120)
            rec['milp_min_realizable_cover'] = k if not isinstance(k, tuple) else k[0]
        else:
            rec['lp_realizable'] = None
            rec['uncovered_by_projective'] = bin(full & ~allr).count('1')
        out.append(rec)
        print(json.dumps(rec, default=str), flush=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'upper_consistency_out.json'), 'w'),
              indent=1, default=str)


if __name__ == '__main__':
    main()
