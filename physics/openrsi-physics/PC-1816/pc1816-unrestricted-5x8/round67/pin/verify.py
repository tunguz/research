"""Exact check of the pinned 18-word test in Q(omega)."""

from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Re-enable assertions")


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0] - a[1]*b[1]


def bar(a):
    return a[0] - a[1], -a[1]


def dot(a, b):
    return add(mul(bar(a[0]), b[0]), mul(bar(a[1]), b[1]))


def det(a, b):
    return add(mul(a[0], b[1]), neg(mul(a[1], b[0])))


ZERO, ONE = (0, 0), (1, 0)
W = (ONE, (0, 1), (-1, -1))
J = range(3)
tails = [(W[(i+j) % 3], W[(i-j) % 3]) for i in J for j in J]
Z = tails + [(ZERO, neg(x)) for x in W] + [(neg(x), ZERO) for x in W]
words = [w for w in product(J, range(3, 6), range(6, 9))
         if len({a % 3 for a in w}) == 2]


def vector(z):
    return z[0] + z[1]  # concatenated coordinates on 1, omega


def vanishes(a, z):
    return dot(tails[a], z) == neg(ONE)


def triple_cost(z):
    """Collinear plane vectors have covariance eigenvalue two."""
    assert len(z) == 3
    assert all(sum(c) == 0 for c in zip(*map(vector, z)))
    assert all(det(x, y) == ZERO for x, y in combinations(z, 2))
    assert all(dot(x, x) == (2, 0) and x in tails for x in z)


def classify(family):
    # Every surviving slot hits one label per word.
    common = set.intersection(*map(set, family))
    assert len(common) <= 1
    z = [v for v in Z if all(any(vanishes(a, v) for a in w) for w in family)]
    if common:
        a, = common
        others = [v for v in z if not vanishes(a, v)]
        scalar = [dot(tails[a], v) for v in others]
        if all(x[1] > 0 for x in scalar) or all(x[1] < 0 for x in scalar):
            # Imaginary parts have the same strict sign, leaving only -1.
            return 'singleton impossible'
        assert set(scalar) == {(1, 1), (0, -1)} and len(scalar) == 2
        u, v = others
        mean = tuple(neg(add(x, y)) for x, y in zip(u, v))
        assert vanishes(a, mean)
        triple_cost(others + [mean])
        return 'singleton cost'
    # Strict integer separating form rules out all mean-zero distributions.
    if any(all(sum(x*y for x, y in zip(h, vector(v))) > 0 for v in z)
           for h in product(range(-2, 3), repeat=4)):
        return 'finite impossible'
    # A distribution on a noncollinear real triangle averaging to zero
    # is unique. A fourth point (if present) lies outside its real span.
    assert len(z) in (3, 4)
    corners = [v for v in z if dot(v, v) == (2, 0)]
    triple_cost(corners)
    a, b, _ = corners
    assert any(x*v != y*u for (x, y), (u, v)
               in combinations(zip(vector(a), vector(b)), 2))
    if len(z) == 4:
        extra, = [v for v in z if v not in corners]
        assert det(a, extra) != ZERO
    return 'finite cost'


def positive_control():
    """Five Bob inputs covering all 27 completions of the double-pin word."""
    triples = [[tails[3*i+j] for i in J] for j in J] + [Z[9:12], Z[12:15]]
    all_words = set(product(J, range(3, 6), range(6, 9)))
    blocked = []
    for vs in triples:
        assert all(sum(c) == 0 for c in zip(*map(vector, vs)))
        # Each z has squared norm at most two, hence zz* <= 2I.
        assert all(dot(z, z) in (ONE, (2, 0)) for z in vs)
        blocked.append({w for w in all_words
                        if all(any(vanishes(a, z) for a in w) for z in vs)})
    assert list(map(len, blocked)) == [8, 8, 8, 6, 6]
    assert set.union(*blocked) == all_words
    assert all(set.union(*(blocked[:i]+blocked[i+1:])) != all_words for i in range(5))
    print("PASS pinned control, 5 inputs block 27/27 completions")


def main():
    assert len(words) == 18 and len(set(Z)) == 15
    for i in J:
        for a, b in combinations(tails[3*i:3*i+3], 2):
            assert dot(a, b) == neg(ONE)
    for a, b in combinations(range(9), 2):
        # Distinct equations with parallel normals are inconsistent.
        assert tails[a] != tails[b]
        hits = [z for z in Z if vanishes(a, z) and vanishes(b, z)]
        assert len(hits) == int(det(tails[a], tails[b]) != ZERO)
    counts = Counter(classify(f) for f in combinations(words, 3))
    assert counts == {'finite impossible': 594, 'finite cost': 42,
                      'singleton impossible': 162, 'singleton cost': 18}
    assert 8*2 < len(words)
    print("PASS", dict(counts))
    print("PASS 816 triples, 756 impossible, 60 force a trine value at least 2g")
    positive_control()


if __name__ == "__main__":
    main()
