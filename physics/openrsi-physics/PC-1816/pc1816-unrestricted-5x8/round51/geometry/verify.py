#!/usr/bin/env python3
"""Check the Hesse basis split and forced blockers, in Z[omega]."""

from collections import Counter
from itertools import combinations, product

ZERO, ONE, W, W2 = (0, 0), (1, 0), (0, 1), (-1, -1)
ROOTS = ONE, W, W2
D = range(3)


def check(condition):
    if not condition:
        raise ArithmeticError("exact Hesse check failed")


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def mul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def scale(n, x):
    return n * x[0], n * x[1]


def conj(x):
    return x[0] - x[1], -x[1]


def dot(x, y):
    return add(*(mul(conj(a), b) for a, b in zip(x, y)))


def norm(x):
    a, b = dot(x, x)
    check(a > 0 and b == 0)
    return a


def squared_overlap(x, y):
    z = dot(x, y)
    n, b = mul(z, conj(z))
    check(b == 0)
    return n, norm(x) * norm(y)


def projector3(x):
    k, r = divmod(3, norm(x))
    check(r == 0)
    return tuple(tuple(scale(k, mul(a, conj(b))) for b in x) for a in x)


def kernel_matrix(word):
    terms = [projector3(x) for x in word]
    # Integer matrix 3 K
    return tuple(tuple(add((-6 * (i == j), 0), *(p[i][j] for p in terms))
                       for j in D) for i in D)


def det(A):
    def term(i, j, k):
        return mul(A[0][i], mul(A[1][j], A[2][k]))
    a, b = add(term(0, 1, 2), term(1, 2, 0), term(2, 0, 1),
               scale(-1, term(0, 2, 1)), scale(-1, term(2, 1, 0)),
               scale(-1, term(1, 0, 2)))
    check(b == 0)
    return a


def act(A, x):
    return tuple(add(*(mul(a, b) for a, b in zip(row, x))) for row in A)


def canonical(x):
    # A projective key obtained by dividing through by the first nonzero
    # component. Keep a primitive, common-denominator integer tuple.
    from math import gcd
    z = next(y for y in x if y != ZERO)
    entries = [a for y in x for a in mul(y, conj(z))]
    g = gcd(*entries)
    return tuple(a // g for a in entries)


def main():
    axes = tuple(tuple(ONE if i == j else ZERO for j in D) for i in D)
    fourier = tuple((ONE, ROOTS[i], ROOTS[-i]) for i in D)
    candidates = [(ONE, a, b) for a, b in product(ROOTS, repeat=2)]
    remaining = [x for x in candidates if all(
        3 * squared_overlap(x, y)[0] == squared_overlap(x, y)[1]
        for y in fourier)]
    triples = [t for t in combinations(remaining, 3)
               if all(dot(x, y) == ZERO for x, y in combinations(t, 2))]
    check(len(remaining) == 6 and len(triples) == 2)
    check(set(triples[0]).isdisjoint(triples[1]))
    bases = [axes, fourier] + triples
    for basis in bases:
        check(all(dot(x, y) == ZERO for x, y in combinations(basis, 2)))
    for first, second in combinations(bases, 2):
        for x, y in product(first, second):
            n, d = squared_overlap(x, y)
            check(3 * n == d)

    words = list(product(*bases))
    supports = Counter()
    rays = {}
    singular = 0
    for word in words:
        A = kernel_matrix(word)
        if det(A) == 0:
            singular += 1
            continue
        check(det(A) > 0)
        out = [act(A, p) for p in word]
        check(all(dot(x, y) == ZERO for x, y in zip(word, out)))
        support = frozenset(canonical(x) for x in out)
        check(len(support) == 4)
        rays.update({canonical(x): x for x in out})
        supports[support] += 1
    check(len(words) == 81 and singular == 9)
    check(len(supports) == 12 and set(supports.values()) == {6})
    covered = set()
    for support in supports:
        out = [rays[k] for k in support]
        axes = [x for x in out if all(dot(x, y) == ZERO for y in out if x != y)]
        check(len(axes) == 1)
        trine = [x for x in out if x not in axes]
        for x, y in combinations(trine, 2):
            n, d = squared_overlap(x, y)
            check(4 * n == d)
        for word in words:
            if all(any(dot(x, y) == ZERO for x in word) for y in out):
                covered.add(word)
    check(covered == set(words))
    print("Four MUBs, 72 nonsingular words, 12 forced POVMs, 81/81 covered.")


if __name__ == "__main__":
    main()
