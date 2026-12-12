#!/usr/bin/env python3
"""Standalone exact checker (standard library only) for the single-word cuts of
the outer region W' of the seven-basis Fourier configuration.

Each cut is a word w (one ray per Alice basis, indices into the ray table of
the certificate) and an integer Hermitian matrix H over Z[w] (pairs (a, b) =
a + b w).  The check: H restricted to every plane a^perp, a a ray of w, is
positive semidefinite (2x2 compression: both diagonal entries and the
determinant are >= 0).  Consequence: if every word is excludable at the
marginal G (G lies in sum_{a in w} PSD(a^perp)), then Tr(H G) >= 0.

It also checks the six structured cuts through I/3, which give for every G in W
    G33 - G11 >= |G12|  and  G33 - G22 >= |G12|     (hence G33 >= 1/3),
using: for z in {zeta, -1, conj zeta} the forms G33 - G11 + 2 Re(conj(z) G12)
are among the cuts, and min over these three z of 2 Re(conj(z) G12) <= -|G12|.
Usage: python3 verify_cuts.py CUTS.json RAYTABLE_CERT.json
"""
import json
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
from verify_ball import (configuration, geometry, canon, qform, read_hermitian, norm, conj, ZERO, ZETA)  # noqa: E402


def main():
    assert __debug__
    cuts = json.load(open(sys.argv[1]))['cuts']
    table = json.load(open(sys.argv[2]))['ray_table']
    tab = [[tuple(tuple(int(t) for t in z) for z in a) for a in B] for B in table]
    bases = configuration()
    rays, lines, inc, planes = geometry(bases)
    assert {frozenset(canon(a) for a in B) for B in tab} == {frozenset(canon(a) for a in B) for B in bases}
    ray_index = {canon(a): s for s, a in enumerate(rays)}
    ok = 0
    structured = {}
    for c in cuts:
        w = c['word']
        H = read_hermitian(c['H'])
        assert len(w) == 7
        wr = [tab[x][o] for x, o in enumerate(w)]
        for a in wr:
            u1, u2 = planes[ray_index[canon(a)]]
            p = qform(H, u1, u1)
            q = qform(H, u2, u2)
            r = qform(H, u1, u2)
            assert p[1] == 0 and q[1] == 0
            assert p[0] >= 0 and q[0] >= 0 and p[0] * q[0] - norm(r) >= 0, 'cut not PSD on a plane of its word'
        ok += 1
        # structured cuts: diag(-1,0,1) or diag(0,-1,1) with a unit sixth-root (1,2) entry, zero elsewhere
        d = (H[0][0][0], H[1][1][0], H[2][2][0])
        if d in ((-1, 0, 1), (0, -1, 1)) and H[0][2] == ZERO and H[1][2] == ZERO and H[0][1] in ZETA:
            structured.setdefault(d, set()).add(H[0][1])
    # the three phases needed: H01 = zeta, -1, conj(zeta)  (cut value G33 - G11 + 2 Re(conj(H01)... ) see docstring)
    need = {ZETA[1], ZETA[3], ZETA[5]}
    lemma = all(d in structured and need <= structured[d] for d in ((-1, 0, 1), (0, -1, 1)))
    print(json.dumps({'verdict': 'OK', 'cuts_checked': ok,
                      'structured_cuts_present': {str(k): sorted(map(str, v)) for k, v in structured.items()},
                      'lemma_G33_minus_Gii_ge_abs_G12': lemma}))


if __name__ == '__main__':
    main()
