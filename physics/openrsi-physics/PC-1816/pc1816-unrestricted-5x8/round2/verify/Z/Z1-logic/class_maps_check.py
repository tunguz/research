#!/usr/bin/env python3
"""Exact check of the class-161 membership maps (monomial unitaries) for
eis21_24:Z6c_13_o6 and its 5 claimed equivalents.  For each member, the
member configuration is rebuilt exactly from the same seed columns with its
own generator, and every member basis must be the image D P (target basis)
of a target basis, D = diag of phases in {1, w, w^2, -1, ...} rounded from
the stored float phases (exact sixth roots), P the stored permutation, and
conj applied if stated.  Also the converse (bijection of bases).
"""
import cmath
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep_check import W, ONE, ZERO, parse, hip, parallel, build  # noqa: E402

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
PC = os.path.join(ROOT, 'round2', 'phasecopy')

z = W(1, 1)
ZP = [ONE]
for _ in range(5):
    ZP.append(ZP[-1] * z)


def phase_exact(phi):
    k = round(phi / (cmath.pi / 3)) % 6
    assert abs(cmath.exp(1j * phi) - cmath.exp(1j * k * cmath.pi / 3)) < 1e-9, phi
    return ZP[k]


def apply_map(v, perm, conj, phases):
    # numerical meaning in dedup: need to test both conventions of perm
    out = [None] * 3
    for i in range(3):
        out[i] = v[perm[i]]
    if conj:
        out = [t.cj() for t in out]
    return [phases[i] * out[i] for i in range(3)]


def apply_map_inv(v, perm, conj, phases):
    out = [None] * 3
    for i in range(3):
        out[perm[i]] = v[i]
    if conj:
        out = [t.cj() for t in out]
    return [phases[i] * out[i] for i in range(3)]


def same_config(A, B):
    if len(A) != len(B):
        return False
    used = set()
    for Ba in A:
        hit = None
        for j, Bb in enumerate(B):
            if j in used:
                continue
            if all(any(parallel(u, v) for v in Bb) for u in Ba):
                hit = j
                break
        if hit is None:
            return False
        used.add(hit)
    return True


if __name__ == '__main__':
    cls = json.load(open(os.path.join(PC, 'data', 'z6c_classes.json')))
    c = [x for x in cls if x['class'] == 161][0]
    base_cert = json.load(open(os.path.join(PC, 'certs', 'pairsW_target.json')))
    T, _ = build(base_cert)
    res = {}
    for name in c['members']:
        gen = [int(name.split('_')[2][0]), int(name.split('_')[2][1])]
        cert = dict(base_cert)
        cert['gen'] = gen
        Mb, _ = build(cert)
        mp = c['maps'][name]
        if mp == 'identity':
            res[name] = {'gen': gen, 'equal': same_config(T, Mb)}
            continue
        ph = [phase_exact(p) for p in mp['phases']]
        ok = False
        how = None
        for f, lab in ((apply_map, 'v[perm]'), (apply_map_inv, 'inverse perm')):
            img = [[f(v, mp['perm'], mp['conj'], ph) for v in B] for B in T]
            if same_config(img, Mb):
                ok, how = True, lab
                break
            # also allow the map to go member -> target
            img2 = [[f(v, mp['perm'], mp['conj'], ph) for v in B] for B in Mb]
            if same_config(img2, T):
                ok, how = True, lab + ' (member->target)'
                break
        res[name] = {'gen': gen, 'm': len(Mb), 'map': mp, 'exact_equivalent': ok, 'convention': how}
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'class_maps_check.json'), 'w'), indent=1)
