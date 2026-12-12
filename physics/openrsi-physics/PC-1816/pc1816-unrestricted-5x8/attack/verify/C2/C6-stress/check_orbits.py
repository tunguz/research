#!/usr/bin/env python3
"""(1) Rebuild E57 exactly and check it matches search/library_sweep's numeric
indexing (rays and bases).  (2) Rebuild the monomial(6th roots)+conjugation
group exactly, check every element maps bases to bases, count distinct base
permutations.  (3) Orbits of all C(22,6) subsets via min-bitmask canonical
forms; check the track's 331 representatives meet every orbit exactly once.
Also compute the orbits of 6-sets containing a Cabello 5-set [0,10,13,18,21]."""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, HERE)
import eis  # noqa

R, B = eis.e57_library()
print('exact rays', len(R), 'bases', len(B))

# compare with the track's numeric library
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa
LS.init('e57')
assert len(LS.RAYS) == len(R) and LS.BASES == B, 'indexing mismatch'
for i, v in enumerate(R):
    z = eis.to_complex(v); z = z / np.linalg.norm(z)
    assert abs(abs(np.vdot(z, LS.RAYS[i])) - 1) < 1e-12
print('indexing identical to search/library_sweep (rays and bases)')

keyidx = {eis.key(v): i for i, v in enumerate(R)}
bidx = {tuple(sorted(b)): j for j, b in enumerate(B)}
Z6 = [np.array(z, dtype=np.int64) for z in eis.ZETA6]
perms = set()
nmaps = 0
for P in itertools.permutations(range(3)):
    for a in range(6):
        for b in range(6):
            for cj in (False, True):
                D = np.array([[1, 0], Z6[a], Z6[b]], dtype=np.int64)
                rp = []
                for v in R:
                    w = eis.econj(v) if cj else v
                    w = w[list(P)]
                    w = eis.emul(D, w)
                    rp.append(keyidx[eis.key(w)])        # KeyError would mean not a symmetry
                assert sorted(rp) == list(range(len(R)))
                bp = tuple(bidx[tuple(sorted(rp[i] for i in bb))] for bb in B)
                nmaps += 1
                perms.add(bp)
perms = np.array(sorted(perms), dtype=np.int64)
print('maps', nmaps, 'distinct base permutations', len(perms))

nb = len(B)
lo = np.zeros((len(perms), 1 << 11), dtype=np.int64)
hi = np.zeros((len(perms), 1 << 11), dtype=np.int64)
for g, p in enumerate(perms):
    for m in range(1 << 11):
        s_lo = 0; s_hi = 0
        for bit in range(11):
            if m >> bit & 1:
                s_lo |= 1 << int(p[bit])
                if bit + 11 < nb:
                    s_hi |= 1 << int(p[bit + 11])
        lo[g, m] = s_lo; hi[g, m] = s_hi


def canon(masks):
    masks = np.asarray(masks, dtype=np.int64)
    img = lo[:, masks & 2047] | hi[:, masks >> 11]
    return img.min(axis=0)


def tomask(c):
    return sum(1 << i for i in c)


allc = list(itertools.combinations(range(nb), 6))
allm = np.array([tomask(c) for c in allc], dtype=np.int64)
can = canon(allm)
orbits = np.unique(can)
print('6-subsets', len(allc), 'orbits', len(orbits))
reps = json.load(open(os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results', 'e57_six_reps.json')))['reps']
rc = canon([tomask(r) for r in reps])
print('track reps', len(reps), 'distinct orbits hit', len(set(rc.tolist())),
      'all orbits hit', set(rc.tolist()) == set(orbits.tolist()))
# orbit sizes
vals, counts = np.unique(can, return_counts=True)
size = dict(zip(vals.tolist(), counts.tolist()))
rep_of = {int(c): tuple(r) for c, r in zip(rc.tolist(), reps)}
# 6-sets containing the Cabello 5-set (and its images)
cab = [0, 10, 13, 18, 21]
c5can = canon([tomask(cab)])[0]
cab_orbit5 = set()
all5 = list(itertools.combinations(range(nb), 5))
can5 = canon(np.array([tomask(c) for c in all5]))
cab5 = [c for c, k in zip(all5, can5.tolist()) if k == c5can]
print('Cabello 5-set orbit size', len(cab5), cab5[:6])
sup = set()
for c in cab5:
    for b in range(nb):
        if b not in c:
            sup.add(int(canon([tomask(c) | (1 << b)])[0]))
print('orbits of 6-sets containing a Cabello 5-set:', len(sup), sorted(rep_of[k] for k in sup))
json.dump({'rays': len(R), 'bases': nb, 'distinct_group_perms': len(perms), 'orbits6': len(orbits),
           'track_reps_hit_all_orbits_once': bool(set(rc.tolist()) == set(orbits.tolist()) and len(set(rc.tolist())) == len(reps)),
           'orbit_size_of_rep': {str(list(rep_of[k])): size[k] for k in rep_of},
           'cabello5_orbit_size': len(cab5),
           'orbits_containing_cabello5': sorted([list(rep_of[k]) for k in sup])},
          open(os.path.join(HERE, 'orbits_check.json'), 'w'), indent=1)
