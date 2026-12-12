#!/usr/bin/env python3
"""For each seed, check whether two sign copies D_s O, D_t O coincide as bases but with a
nontrivial column permutation (then the lemma's 'word' assigns two different rays to one merged
basis; the conclusion still holds by cone monotonicity, but the word is not literally valid)."""
import json, sys
import numpy as np
SIGNS = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
def same_ray(u, v):
    return abs(abs(np.vdot(u, v)) - 1) < 1e-9
fam = sys.argv[1]
out = {}
for f in ['seeds_real120.json', 'seeds_eis21.json', 'seeds_gauss26.json']:
    seeds = json.load(open(fam + '/data/' + f))
    perm_merge = []
    aligned_merge = 0
    for i, s in enumerate(seeds):
        O = np.array([[complex(*z) for z in row] for row in s['matrix']])
        C = [np.diag(np.array(d, dtype=complex)) @ O for d in SIGNS]
        for a in range(4):
            for b in range(a + 1, 4):
                match = [[same_ray(C[a][:, p], C[b][:, q]) for q in range(3)] for p in range(3)]
                if all(any(row) for row in match):          # same basis
                    if all(match[p][p] for p in range(3)):
                        aligned_merge += 1
                    else:
                        perm_merge.append((i, s.get('n', s.get('k')), a, b))
    out[f] = {'aligned_coincidences': aligned_merge, 'permuted_coincidences': perm_merge}
    print(f, 'aligned coincident copy pairs', aligned_merge, ' coincident with column permutation:', len(perm_merge), perm_merge[:10])
json.dump(out, open('copy_alignment.json', 'w'), indent=1)
