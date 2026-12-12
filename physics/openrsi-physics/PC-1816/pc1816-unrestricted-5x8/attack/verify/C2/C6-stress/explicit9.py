#!/usr/bin/env python3
"""Realisability of the 9-setting projective covers for the five claimed 9-orbits
(plus the Cabello 5-set positive control), checked EXACTLY:
explicit Eisenstein-integer Bob bases (pairwise orthogonal, exact), actual
exclusion sets recomputed word by word, union = all words."""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import eis  # noqa
import c6lib as L  # noqa

R, B = eis.e57_library()
E = np.array([[[1, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 0]], [[0, 0], [0, 0], [1, 0]]], dtype=np.int64)


def basis_from(kind, vecs):
    if kind in ('ii', 'iii'):
        return list(vecs)
    if kind == 'iv':
        r = vecs[0]
        for e in E:
            b2 = eis.perp(r, e)
            if np.any(b2):
                return [r, b2, eis.perp(r, b2)]
    raise ValueError(kind)


out = {}
for idx in [(0, 10, 13, 18, 21), (0, 1, 10, 13, 18, 21), (0, 10, 11, 13, 18, 21), (0, 10, 11, 12, 16, 19),
            (1, 4, 10, 13, 18, 21), (1, 4, 11, 14, 16, 19)]:
    mm, masks, S, dirs, slots = L.config_masks(R, B, idx, return_kinds=True)
    m = len(idx)
    words = list(itertools.product(range(3), repeat=m))
    expl = [q for q in mm if masks[q][0] != 'v']
    ok, ch = L.sat_cover(expl, 3 ** m, 9)
    assert ok
    bobs = [basis_from(*masks[expl[j]]) for j in ch]
    covered = set()
    allorth = True
    for bb in bobs:
        for u, v in itertools.combinations(bb, 2):
            if np.any(eis.inner(u, v)):
                allorth = False
        assert all(np.any(b) for b in bb)
        # orthogonality table slot x Bob outcome (exact)
        Z = [[not np.any(eis.inner(slots[s], b)) for b in bb] for s in range(3 * m)]
        for wi, w in enumerate(words):
            if all(any(Z[3 * x + w[x]][j] for x in range(m)) for j in range(3)):
                covered.add(wi)
    # LP lower bound (exact rational) for the conservative family
    lpv, cert = L.lp_dual_certificate(mm, 3 ** m)
    rec = {'bob_bases': len(bobs), 'pairwise_orthogonal_exact': allorth, 'words': len(words),
           'covered': len(covered), 'kinds': [masks[expl[j]][0] for j in ch],
           'exact_lp_lower_bound': str(cert),
           'bob_vectors_eisenstein_(a+b*omega)': [[b.tolist() for b in bb] for bb in bobs]}
    out[str(list(idx))] = rec
    print(idx, {k: v for k, v in rec.items() if not k.startswith('bob_vectors')}, flush=True)
json.dump(out, open(os.path.join(HERE, 'results', 'explicit9.json'), 'w'), indent=1)
