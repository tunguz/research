#!/usr/bin/env python3
"""Independent exact check of claim E1-W part (b) (cert_member.json), written
from scratch: arithmetic in sympy's algebraic field QQ<sqrt(-3)> (ANP elements),
rays from the cert's 'bases' (identical to the E57 library bases, see
check_bases.py).

Checks, for each of the 729 words (each exactly once):
  * every term (v, c) has c > 0 rational, v nonzero, v^dag a = 0 for some ray a of w
    (so F = c v v^dag annihilates that ray: the POVM element excludes w);
  * sum_k c_k v_k v_k^dag = I exactly.
Also classifies every vector: an Alice ray direction, a special line (common
perpendicular of >= 2 rays from different settings), or other; counts words that
use only special lines / rays, and lists the words using other vectors.
Also a float cross-check with numpy (max deviation of the sum from I and of the
orthogonality).
"""
import itertools
import json
import os

import numpy as np
import sympy as sp
from sympy.polys.domains import QQ

E1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
OUT = os.path.dirname(os.path.abspath(__file__))

K = QQ.algebraic_field(sp.sqrt(-3))
r3 = K.from_sympy(sp.sqrt(-3))
ONE = K.one
ZERO = K.zero
half = K.from_sympy(sp.Rational(1, 2))
zeta = half + half * r3          # e^{i pi/3}
zp = [ONE]
for _ in range(5):
    zp.append(zp[-1] * zeta)
assert zp[-1] * zeta == ONE


def conjK(x):
    # x = p + q sqrt(-3)  ->  p - q sqrt(-3)
    s = K.to_sympy(x)
    return K.from_sympy(sp.expand(sp.conjugate(s)))


CONJ_CACHE = {}


def cj(x):
    key = repr(x)
    if key not in CONJ_CACHE:
        CONJ_CACHE[key] = conjK(x)
    return CONJ_CACHE[key]


def hdot(u, v):
    s = ZERO
    for a, b in zip(u, v):
        s += cj(a) * b
    return s


def main():
    d = json.load(open(os.path.join(E1, 'cert_member.json')))
    bases = d['bases']
    rays = [[[zp[k % 6] for k in r] for r in B] for B in bases]
    flat = [(x, o, rays[x][o]) for x in range(6) for o in range(3)]
    # numeric rays for classification
    zf = np.exp(1j * np.pi / 3)
    nrays = [np.array([zf ** k for k in r]) for B in bases for r in B]
    slot = [(x, o) for x in range(6) for o in range(3)]

    def classify(vn):
        vn = vn / np.linalg.norm(vn)
        inc = [s for s in range(18) if abs(np.vdot(vn, nrays[s])) < 1e-9]
        if any(abs(abs(np.vdot(vn, nrays[s] / np.sqrt(3))) - 1) < 1e-9 for s in range(18)):
            kind = 'alice_ray'
        elif len(set(slot[s][0] for s in inc)) >= 2:
            kind = 'special_line'
        else:
            kind = 'other'
        return kind, inc

    seen = set()
    maxdev = 0.0
    words_nonspecial = []
    kinds_count = {}
    nterms = 0
    for item in d['words']:
        w = tuple(item['word'])
        assert len(w) == 6 and all(o in (0, 1, 2) for o in w)
        assert w not in seen
        seen.add(w)
        acc = [[ZERO] * 3 for _ in range(3)]
        accn = np.zeros((3, 3), dtype=complex)
        word_kinds = set()
        for vec, cstr in item['terms']:
            nterms += 1
            c = K.from_sympy(sp.Rational(cstr))
            assert sp.Rational(cstr) > 0
            v = [K.from_sympy(sp.Integer(p) + sp.Integer(q) * sp.sqrt(-3)) for p, q in vec]
            assert any(x != ZERO for x in v)
            hits = [(x, o) for x, o in enumerate(w) if hdot(v, rays[x][o]) == ZERO]
            assert hits, ('term hits no ray of word', w, vec)
            for i in range(3):
                for j in range(3):
                    acc[i][j] += c * v[i] * cj(v[j])
            vn = np.array([p + q * 1j * np.sqrt(3) for p, q in vec])
            accn += float(sp.Rational(cstr)) * np.outer(vn, vn.conj())
            for x, o in hits:
                a = nrays[3 * x + o]
                maxdev = max(maxdev, abs(np.vdot(vn, a)) / np.linalg.norm(vn))
            kind, inc = classify(vn)
            word_kinds.add(kind)
            kinds_count[kind] = kinds_count.get(kind, 0) + 1
        for i in range(3):
            for j in range(3):
                assert acc[i][j] == (ONE if i == j else ZERO), ('sum != I', w, i, j, acc[i][j])
        maxdev = max(maxdev, float(np.abs(accn - np.eye(3)).max()))
        if 'other' in word_kinds:
            words_nonspecial.append(list(w))
    assert len(seen) == 729 == 3 ** 6
    print('PART (b) independent: 729 distinct words, %d terms; every term orthogonal to a ray of its word;'
          ' every POVM sums exactly to I' % nterms)
    print('vector kinds:', kinds_count)
    print('words using a vector that is neither an Alice ray nor a special line: %d' % len(words_nonspecial))
    print(sorted(words_nonspecial))
    print('float cross-check max deviation: %.3e' % maxdev)
    json.dump({'n_words': 729, 'n_terms': nterms, 'all_exact_ok': True, 'vector_kinds': kinds_count,
               'words_with_nonspecial_vectors': sorted(words_nonspecial),
               'n_words_special_only': 729 - len(words_nonspecial), 'float_maxdev': maxdev},
              open(os.path.join(OUT, 'indep_member.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
