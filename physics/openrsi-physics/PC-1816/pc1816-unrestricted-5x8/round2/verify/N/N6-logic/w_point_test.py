#!/usr/bin/env python3
"""Spot check of 'W = {I/3}' for the ten E57 seven-basis orbits (verifier
N6-logic, NUMERICAL), with a code path different from track N's solve_W:
for G = I/3 + eps * D (D a unit-Frobenius traceless Hermitian direction:
the 16 signed Gell-Mann directions and 16 random ones), test every word
separately with fastcg.FastCone at fixed G (G in K(w) = cone of the
generators eligible for w).  If W = {I/3}, every such G must fail for some
word.  Also confirms G = I passes all words (I/3 in W).
Output: w_point_test.json
"""
import json
import os
import sys

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ANY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
sys.path.insert(0, ANY)
import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402

ORBITS = [[0, 1, 2, 3, 10, 12, 14], [0, 1, 2, 4, 10, 12, 14], [0, 1, 2, 10, 11, 12, 13], [0, 1, 2, 10, 11, 12, 14],
          [0, 1, 4, 7, 10, 12, 14], [0, 1, 4, 8, 10, 12, 14], [0, 1, 4, 10, 12, 14, 17], [0, 10, 11, 12, 14, 17, 18],
          [10, 11, 12, 13, 14, 16, 19], [10, 11, 13, 14, 16, 18, 19]]


def word_elig(cone, nw):
    el = []
    for w in range(nw):
        e = 0
        for g, mk in enumerate(cone.masks):
            if (mk >> w) & 1:
                e |= 1 << g
        el.append(e)
    return el


def in_W(C, G, el):
    cone = FG.FastCone(C, G=G)
    cone.masks = cone.masks
    for w, e in enumerate(el):
        if not cone.feasible(e):
            return False, w
    return True, None


def main():
    eps = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-3
    rng = np.random.default_rng(7)
    dirs = []
    for D in core.gellmann():
        D = np.asarray(D, dtype=complex)
        D = D / np.linalg.norm(D)
        dirs += [D, -D]
    for _ in range(16):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        H = A + A.conj().T
        H -= np.trace(H) / 3 * np.eye(3)
        dirs.append(H / np.linalg.norm(H))
    out = []
    for idx in ORBITS:
        C = PC.Config(core.alice_from('e57', idx))
        cone0 = FG.FastCone(C, G=np.eye(3))
        el = word_elig(cone0, len(C.words))
        okI, _ = in_W(C, np.eye(3) / 3, el)
        npass = 0
        for D in dirs:
            ok, _ = in_W(C, np.eye(3) / 3 + eps * D, el)
            npass += ok
        rec = {'idx': idx, 'eps': eps, 'I3_in_W': okI, 'n_dirs': len(dirs), 'n_perturbed_points_in_W': npass}
        print(json.dumps(rec), flush=True)
        out.append(rec)
    json.dump({'label': 'numerical', 'results': out}, open(os.path.join(HERE, 'w_point_test_eps%g.json' % eps), 'w'), indent=1)


if __name__ == '__main__':
    main()
