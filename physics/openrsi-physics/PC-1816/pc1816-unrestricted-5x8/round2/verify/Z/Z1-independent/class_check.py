#!/usr/bin/env python3
"""Exact check of the class-161 bookkeeping and the eigenvalue range of the
certified points (standard library + numpy for eigenvalues only).

1. Every member eis21_24:Z6c_ab_o6 of class 161 is rebuilt exactly (Q(omega))
   from seed 24 and generator (a, b), matched ray-by-ray to round one's
   cfg_eis.json floats, and an exact monomial map (permutation, sixth-root
   phases, optional complex conjugation) is searched that carries its set of
   bases onto the target's set of bases.  A unitary/antiunitary change of
   Alice's basis maps perfect strategies to perfect strategies with the same
   number of Bob settings (and G to U G U^dag, or its conjugate), so the
   every-state bound transfers to every member.
2. Exact-to-float eigenvalues of the certified points.
Writes class_check.json.
"""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_check as X  # noqa: E402  (our own exact arithmetic)

CLS = os.path.join(X.ROOT, 'round2', 'phasecopy', 'data', 'z6c_classes.json')


def apply_monomial(B, perm, ph, conj):
    # v -> D P v (or D P conj(v)); (P v)_i = v_perm[i]
    out = []
    for v in B:
        w = [X.cj(t) for t in v] if conj else v
        out.append([X.mul(X.zpow(ph[i]), w[perm[i]]) for i in range(3)])
    return out


def same_basis(B, C):
    return all(any(X.parallel(u, v) for v in C) for u in B)


def same_config(A, T):
    used = set()
    for B in A:
        hit = None
        for j, C in enumerate(T):
            if j not in used and same_basis(B, C):
                hit = j
                break
        if hit is None:
            return False
        used.add(hit)
    return len(used) == len(T)


def main():
    from fractions import Fraction as Fr
    cert = json.load(open(X.CERTS['pairsW']))
    cols = [[(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    cfg = {c['name']: c for c in json.load(open(X.CFG))}
    cls = json.load(open(CLS))[161]
    assert cls['rep'] == X.TARGET
    _, T, _ = X.build_config(cols, (1, 3))
    out = {'class': 161, 'members': {}}
    for name in cls['members']:
        ab = name.split('Z6c_')[1][:2]
        gen = (int(ab[0]), int(ab[1]))
        bases, dist, elems = X.build_config(cols, gen)
        al = cfg[name]['alice']
        match = len(al) == len(bases) == len(dist) and all(
            X.float_prop(bases[x][o], [complex(*z) for z in al[x][o]]) for x in range(len(bases)) for o in range(3))
        found = None
        for perm in itertools.permutations(range(3)):
            for p1 in range(6):
                for p2 in range(6):
                    for conj in (False, True):
                        A = [apply_monomial(B, perm, (0, p1, p2), conj) for B in dist]
                        if same_config(A, T):
                            found = {'perm': list(perm), 'phase_exponents_z': [0, p1, p2], 'conj': conj}
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        out['members'][name] = {'gen': gen, 'n_bases': len(dist), 'cfg_eis_match': match, 'exact_monomial_map_to_target': found}
        print(name, 'bases', len(dist), 'cfg match', match, 'map', found, flush=True)
    # eigenvalues of certified points
    pts = json.load(open(X.CERTS['pointsG']))['points']
    eigs = {}
    for P in pts:
        if P.get('lower_bound_settings') is None:
            continue
        G = np.array([[X.to_c(X.parse(e)) for e in row] for row in P['G']])
        eigs[P['label']] = np.linalg.eigvalsh(G).tolist()
    lo = min(e[0] for e in eigs.values())
    hi = max(e[2] for e in eigs.values())
    out['certified_point_eigs'] = eigs
    out['eig_range_certified_points'] = [lo, hi]
    print('eigenvalue range over certified points: %.5f .. %.5f' % (lo, hi))
    print('argmin', min(eigs, key=lambda k: eigs[k][0]), 'argmax', max(eigs, key=lambda k: eigs[k][2]))
    json.dump(out, open(os.path.join(HERE, 'class_check.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
