#!/usr/bin/env python3
"""C7 audit, part 5 (soundness control on archived data): a 7-subset that
contains a group image of a sub-configuration with a known realizable
projective Bob cover of size k has true POVM cover <= k (a Bob setting that
excludes the restricted word excludes the extended word), hence fractional
POVM cover <= k; its archived lower bound must therefore be <= k.
Known covers: E57 5-subset orbit [0,10,13,18,21] (realizable projective cover 9,
search/results/orbits_e57.json) and the five 6-subset orbits with realizable
projective cover 9 (SUMMARY_C2.json e57_six_projective)."""
import itertools, json, os, sys
import numpy as np
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
SEARCH = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search'
sys.path.insert(0, SEARCH)
import library_sweep as LS, orbit_sweep as OS

if __name__ == '__main__':
    LS.init('e57')
    perms = OS.group_perms(LS.RAYS, LS.BASES, 6).astype(int)
    known = [([0, 10, 13, 18, 21], 9)]
    S = json.load(open(os.path.join(SURV, 'results', 'SUMMARY_C2.json')))
    for idx, k in S['e57_six_projective']['realizable_min_for_conservative_le_9']:
        known.append((idx, k))
    images = []
    for idx, k in known:
        imgs = set(tuple(sorted(p[list(idx)])) for p in perms)
        images.append((idx, k, imgs))
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))]
    out = []
    for r in recs:
        s = set(r['idx'])
        ub = None; why = None
        for idx, k, imgs in images:
            if any(set(im) <= s for im in imgs):
                if ub is None or k < ub:
                    ub, why = k, idx
        if ub is not None:
            out.append({'idx': r['idx'], 'lb': r['lb'], 'cover_ub': ub, 'via': why, 'violation': r['lb'] > ub + 1e-6})
    print('evaluated reps containing a known-cover sub-configuration:', len(out))
    for o in out:
        print(o)
    print('violations:', sum(o['violation'] for o in out))
    json.dump(out, open('subconfig_ub_check.json', 'w'), indent=1)
