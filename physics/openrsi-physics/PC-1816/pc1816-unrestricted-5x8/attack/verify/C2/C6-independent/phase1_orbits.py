#!/usr/bin/env python3
"""Phase 1: exact E57 library, comparison of its indexing with the track's
library (input reading only), own symmetry group, and check that the track's
331 orbit representatives are pairwise inequivalent and their orbits
partition all C(22,6) = 74,613 six-subsets."""
import itertools
import json
import os
import sys
import cmath

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c6_check import build_library, group_base_perms, TRACK, HERE

W = cmath.exp(2j * cmath.pi / 3)


def tocomplex(v):
    return [a + b * W for a, b in v]


def main():
    rays, bases = build_library()
    out = {'nrays': len(rays), 'nbases': len(bases)}
    print('rays', len(rays), 'bases', len(bases))
    # compare with the track's library ordering (reads their input definition)
    try:
        sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'search')))
        import numpy as np
        import library_sweep as LS
        LS.init('e57')
        ok = len(LS.RAYS) == len(rays)
        for i, v in enumerate(rays):
            u = np.array(tocomplex(v)); u = u / np.linalg.norm(u)
            ok &= abs(abs(np.vdot(u, LS.RAYS[i])) - 1) < 1e-9
        ok &= [tuple(b) for b in LS.BASES] == bases
        out['matches_track_indexing'] = bool(ok)
        print('matches track indexing:', ok)
    except Exception as e:      # pragma: no cover
        out['matches_track_indexing'] = 'error: %r' % e
    perms = group_base_perms(rays, bases)
    out['group_size'] = len(perms)
    print('group (distinct base permutations)', len(perms))
    reps = [tuple(r) for r in json.load(open(os.path.join(TRACK, 'e57_six_reps.json')))['reps']]
    out['nreps'] = len(reps)
    seen = {}
    total = 0
    clash = []
    for r in reps:
        orb = set(tuple(sorted(p[b] for b in r)) for p in perms)
        total += len(orb)
        for s in orb:
            if s in seen:
                clash.append((r, seen[s]))
            seen[s] = r
    ncomb = sum(1 for _ in itertools.combinations(range(len(bases)), 6))
    out.update({'sum_orbit_sizes': total, 'distinct_covered': len(seen), 'ncomb': ncomb,
                'clashes': len(clash)})
    print('sum orbit sizes', total, 'distinct', len(seen), 'C(22,6)', ncomb, 'clashes', len(clash))
    json.dump(out, open(os.path.join(HERE, 'phase1_orbits.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
