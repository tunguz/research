#!/usr/bin/env python3
"""Check that the E57 (150) and real2 (2928) orbit representatives used by
claim C3 cover EVERY 5-subset of the library bases under the symmetry group
(monomial unitaries with library root phases + complex conjugation), i.e.
that 'every E57 / real2 orbit' really means every five-basis configuration
of those libraries.  Group from search/orbit_sweep.group_perms (inherited);
the covering check itself is independent (brute force over all subsets)."""
import itertools
import json
import os
import sys

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa: E402
import orbit_sweep as OS    # noqa: E402


def main():
    out = {}
    for lib in ('e57', 'real2'):
        LS.init(lib)
        rays, bases = LS.RAYS, LS.BASES
        perms = OS.group_perms(rays, bases, OS.ROOTS[lib])
        nb = len(bases)
        reps = {tuple(x) for x in json.load(open(os.path.join(ROOT, 'search/results/reps_%s.json' % lib)))}
        # every basis is 3 mutually orthogonal rays
        orth_ok = all(abs(np.vdot(rays[i], rays[j])) < 1e-9 for B in bases for i, j in itertools.combinations(B, 2))
        canon = set()
        missing = []
        nsub = 0
        for S in itertools.combinations(range(nb), 5):
            nsub += 1
            imgs = np.sort(perms[:, list(S)], axis=1)
            c = min(tuple(int(t) for t in row) for row in imgs)
            canon.add(c)
            if c not in reps:
                missing.append(c)
        out[lib] = {'bases': nb, 'group_size': int(len(perms)), 'subsets': nsub, 'distinct_canonical': len(canon),
                    'reps': len(reps), 'subsets_whose_canonical_rep_missing': len(missing),
                    'reps_not_canonical': len(reps - canon), 'bases_orthogonal': orth_ok}
        print(lib, out[lib], flush=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'orbit_check_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
