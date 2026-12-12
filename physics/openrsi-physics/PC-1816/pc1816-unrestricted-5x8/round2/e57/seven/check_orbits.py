#!/usr/bin/env python3
"""Coverage check: every 7-subset of the 22 E57 bases is equivalent, under
the 432-element library symmetry group (search/orbit_sweep.group_perms), to
exactly one of the 644 representatives in survivors/results/e57_seven_reps.json
(canonical form = lexicographically smallest sorted image).  Also recounts
the orbits by Burnside's lemma.  Exact (integer combinatorics)."""
import itertools
import json
import os
import sys

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS   # noqa: E402
import orbit_sweep as OS     # noqa: E402


def main():
    LS.init('e57')
    perms = OS.group_perms(LS.RAYS, LS.BASES, 6).astype(np.int64)     # (432, 22)
    reps = [tuple(r) for r in json.load(open(os.path.join(ROOT, 'attack/povm/survivors/results/e57_seven_reps.json')))['reps']]
    combos = np.array(list(itertools.combinations(range(22), 7)), dtype=np.int64)
    canon = set()
    for s in range(0, len(combos), 5000):
        C = combos[s:s + 5000]
        img = np.sort(perms[:, C], axis=2)                    # (G, n, 7)
        # lexicographic min over G via a base-22 key
        key = np.zeros(img.shape[:2], dtype=np.int64)
        for j in range(7):
            key = key * 22 + img[:, :, j]
        best = img[np.argmin(key, axis=0), np.arange(len(C))]
        canon.update(tuple(int(t) for t in row) for row in best)
    # Burnside: number of orbits = average number of fixed 7-subsets
    fixed = 0
    for p in perms:
        # cycles of p on 22 points; a 7-subset is fixed iff it is a union of cycles
        seen = [False] * 22
        cyc = []
        for i in range(22):
            if not seen[i]:
                L = 0; j = i
                while not seen[j]:
                    seen[j] = True; j = int(p[j]); L += 1
                cyc.append(L)
        # count subsets of cycles with total size 7
        ways = [0] * 8; ways[0] = 1
        for L in cyc:
            for t in range(7, L - 1, -1):
                ways[t] += ways[t - L]
        fixed += ways[7]
    out = {'subsets': int(len(combos)), 'group': int(len(perms)), 'canonical_forms': len(canon),
           'burnside_orbits': fixed / len(perms), 'reps_listed': len(reps), 'reps_unique': len(set(reps)),
           'canonical_eq_reps': canon == set(reps)}
    print(json.dumps(out))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'check_orbits.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
