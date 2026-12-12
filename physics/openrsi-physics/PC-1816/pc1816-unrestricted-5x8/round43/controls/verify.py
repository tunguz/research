#!/usr/bin/env python3
"""Exact Round 43 controls. Materialize the support fixtures with --write."""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
IDX = range(3)
Z, U, W, W2 = (0, 0), (2, 0), (-1, 1), (-1, -1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Each pair (a,b) denotes a+b*i*sqrt(3). U,W,W2 are twice 1,omega,omega^2.
def mul(z, w):
    a, b = z
    c, d = w
    return a*c - 3*b*d, a*d + b*c


def conj(z):
    return z[0], -z[1]


def total(terms):
    re, im = zip(*terms)
    return sum(re), sum(im)


def scale(s, z):
    return s*z[0], s*z[1]


def inner(v, w):
    return total(mul(conj(x), y) for x, y in zip(v, w))


def norm(v):
    return inner(v, v)[0]


def abs2(z):
    return z[0]**2 + 3*z[1]**2


def axes():
    return [tuple(U if j == i else Z for j in IDX) for i in IDX]


def cabello():
    # Physical Alice rays are the conjugates of these signed Fourier vectors.
    # We represent Alice directly and transpose Bob effects over the Bell state.
    fourier = [(U, W, W2), (U, U, U), (W2, W, U)]
    alice = [axes(), fourier]
    for k in (2, 1, 0):
        alice.append([tuple(scale(-1, z) if j == k else z for j, z in enumerate(v))
                      for v in fourier])
    bob = []
    for i, j in combinations(IDX, 2):
        for p in (U, W, W2):
            k = 3 - i - j
            basis = [axes()[k]]
            for sign in (1, -1):
                v = [Z, Z, Z]
                v[i], v[j] = U, scale(sign, p)
                basis.append(tuple(v))
            bob.append(basis)

    def convert(side, factor):
        return [[(F(1, factor * norm(v)), tuple(map(conj, v))) for v in basis]
                for basis in side]
    return convert(alice, 1), convert(bob, 3)


def povm():
    # Alice and Bob each use an axis basis and a complex tetrahedral frame.
    # Bob columns q map to conditional rays T q, T = I + omega |0><1|.
    def frames(phase):
        tetra = [(F(1, 16), (phase, scale(s, U), scale(t, U)))
                 for s, t in product((1, -1), repeat=2)]
        return [[(F(1, 4), v) for v in axes()], tetra]

    def transform(v):
        return (total((v[0], scale(F(1, 2), mul(W, v[1])))), v[1], v[2])

    return frames(W), [[(p/4, transform(v)) for p, v in setting]
                       for setting in frames(W2)]


def support(alice, bob):
    return dict(alice=list(map(len, alice)), bob=list(map(len, bob)),
                rows=[''.join(str(int(inner(v, w) != Z)) for b in bob for _, w in b)
                      for a in alice for _, v in a])


def frame(setting):
    return tuple(tuple(total(scale(p, mul(v[i], conj(v[j]))) for p, v in setting)
                       for j in IDX) for i in IDX)


I = tuple(tuple((int(i == j), 0) for j in IDX) for i in IDX)


def determinant(h):
    a, b, c = (h[j][j][0] for j in IDX)
    u, v, w = h[0][1], h[1][2], h[2][0]
    return (a*b*c + 2*mul(mul(u, v), w)[0]
            - a*abs2(v) - b*abs2(w) - c*abs2(u))


def check_decompositions(alice, bob):
    """Validate a pair of positive decompositions and recover its support."""
    for setting in alice + bob:
        for p, v in setting:
            require(type(p) in (int, F) and p > 0, 'positive rational weight')
            require(len(v) == 3 and all(type(x) in (int, F)
                    for z in v for x in z) and norm(v) > 0, 'nonzero exact vector')

        # Gram matrix for the projectors in the real Hermitian space.
        m = [[F(abs2(inner(u, v))) for _, v in setting] for _, u in setting]
        for k in range(len(m)):
            require(m[k][k] > 0, 'linearly independent effects in each setting')
            for j in range(k+1, len(m)):
                r = m[j][k] / m[k][k]
                m[j] = [a - r*b for a, b in zip(m[j], m[k])]

    require(all(frame(setting) == I for setting in alice), 'Alice POVM completeness')
    g = frame(bob[0])
    require(all(frame(setting) == g for setting in bob), 'common Bob sum')
    require(sum(g[i][i][0] for i in IDX) == 1, 'trace-one marginal')
    require(determinant(g) > 0, 'full rank')
    for a, b in product(alice, bob):
        require(sum(p*q*abs2(inner(u, v)) for p, u in a for q, v in b) == 1,
                'normalized joint probabilities')
    return support(alice, bob), g


def compare_source(path, alice, bob):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() ==
            'ad30f60095a2c219d257ad6da13a6bb55e94c276c54eeba62e3ec5226b8b9772',
            'pinned control-game.json')
    original = json.loads(raw)

    def coord(z):
        if type(z) is int:
            return z, 0
        (a, b), (c, d) = z
        require(b == c == 0, 'unexpected field coordinates')
        return a, d

    def reference(side, transposed):
        return [[(F(*e['weight']) / (3 if transposed else 1),
                  tuple(conj(coord(z)) if transposed else coord(z) for z in e['vector']))
                 for e in setting] for setting in original[side]]
    require(alice == reference('alice', False) and bob == reference('bob', True),
            'original control vectors, weights and labels')


def verify_cabello(mask, alice, bob, g):
    require(g == tuple(tuple(scale(F(1, 3), z) for z in row) for row in I), 'I/3')
    a = [v for setting in alice for _, v in setting]
    b = [v for setting in bob for _, v in setting]
    for setting in alice + bob:
        require(all(inner(u, v) == Z for (_, u), (_, v) in combinations(setting, 2)),
                'orthogonal basis')
    # Equal projectors give one projective ray, even up to complex phase.
    def ray(v):
        return frame([(F(1, norm(v)), v)])
    require(len(set(map(ray, a))) == 15 and len(set(map(ray, a+b))) == 33,
            '15 Alice rays, 33 rays in union')
    hist = Counter(F(abs2(inner(u, v)), norm(u)*norm(v))
                   for s, t in combinations(alice, 2) for (_, u), (_, v) in product(s, t))
    require(hist == {F(1, 9): 18, F(1, 3): 36, F(4, 9): 36}, 'Alice overlaps')
    require(mask['alice'] == [3]*5 and mask['bob'] == [3]*9, 'Cabello profile')
    rows = mask['rows']
    kills = [set() for _ in bob]
    witnesses = [[] for _ in bob]
    for i, word in enumerate(product(IDX, repeat=5)):
        compatible = [[j for j in IDX if all(rows[3*x+t][3*y+j] == '1'
                       for x, t in enumerate(word))] for y in range(9)]
        lost = [y for y in range(9) if not compatible[y]]
        require(lost, 'unexpected classical strategy')
        for y in lost:
            kills[y].add(i)
        if len(lost) == 1:
            # A simultaneous answer on all eight remaining Bob inputs.
            ans = [c[0] if c else None for c in compatible]
            require(all(rows[3*x+t][3*y+j] == '1' for x, t in enumerate(word)
                        for y, j in enumerate(ans) if j is not None), 'deletion witness')
            witnesses[lost[0]].append(dict(index=i, alice=word, bob=ans))

    require(list(map(len, kills)) == [50]*9, '50 kills per setting')
    require(list(map(len, witnesses)) == [8]*9, 'eight private words per deletion')
    # Same labelled, little-endian bitset fingerprint as Round 12.
    packed = b''.join(sum(1 << i for i in k).to_bytes(31, 'little') for k in kills)
    require(sha256(packed).hexdigest() ==
            '8410df1e0acc6f4f995abd68dbe9a0e2903f87ab66dfb3308c557b7c38747bf1',
            'ordered kill sets')
    return witnesses


def verify_povm(mask, alice, bob, g):
    require(mask['alice'] == mask['bob'] == [3, 4], 'POVM profile')
    require(g == (((F(1, 2), 0), (F(-1, 8), F(1, 8)), Z),
                  ((F(-1, 8), F(-1, 8)), (F(1, 4), 0), Z),
                  (Z, Z, (F(1, 4), 0))), 'complex marginal')
    require(determinant(g) == F(1, 64), 'marginal determinant')
    require(all(p*norm(v) == F(3, 4) for p, v in alice[1]), 'Alice tetrahedron')
    # Undo T on conditional rays and undo the squared state factor 1/4.
    def inverse(v):
        return total((v[0], scale(F(-1, 2), mul(W, v[1])))), v[1], v[2]
    physical = [[(4*p, tuple(map(conj, inverse(v)))) for p, v in setting]
                for setting in bob]
    require(all(frame(s) == I for s in physical), 'Bob physical POVMs')
    require(all(p*norm(v) == F(3, 4) for p, v in physical[1]), 'Bob tetrahedron')
    u, v, w = alice[0][0][1], alice[1][0][1], bob[1][0][1]
    require(mul(mul(inner(u, v), inner(v, w)), inner(w, u))[1] != 0,
            'nonreal phase-invariant triple product')
    require(all(mask['rows'][x][y] == '1' for x in (0, 3) for y in (0, 3)),
            'POVM control has a classical strategy')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate both support masks')
    parser.add_argument('--reference', type=Path, help='also match the kit control-game.json')
    parser.add_argument('--deletions', action='store_true', help='print 72 private strategies')
    args = parser.parse_args()
    for name, build in [('cabello', cabello), ('povm', povm)]:
        alice, bob = build()
        mask, g = check_decompositions(alice, bob)
        if name == 'cabello':
            if args.reference:
                compare_source(args.reference, alice, bob)
            witnesses = verify_cabello(mask, alice, bob, g)
        else:
            verify_povm(mask, alice, bob, g)
        directions = {key: [[[[int(x), int(y)] for x, y in v] for _, v in setting]
                            for setting in side] for key, side in [('alice', alice), ('bob', bob)]}
        for key, side in [('alice', alice), ('bob', bob)]:
            require(directions[key] == [[list(map(list, v)) for _, v in setting]
                                        for setting in side], 'nonintegral directions')
        for filename, value, indent in [(name, mask, 2), (name+'_rays', directions, None)]:
            path = HERE / (filename + '.json')
            if args.write:
                path.write_text(json.dumps(value, indent=indent) + '\n')
            require(json.loads(path.read_text()) == value, f'wrong data in {path}')
    print('PASS Cabello 5x9, 33 rays, 243 words covered, 50 kills and 8 private per basis')
    print('PASS 2x2 POVM control, sizes [3,4] on both sides, complex G of determinant 1/64')
    if args.deletions:
        print(json.dumps(witnesses))


if __name__ == '__main__':
    main()
