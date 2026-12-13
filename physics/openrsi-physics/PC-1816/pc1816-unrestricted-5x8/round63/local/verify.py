"""Two full input blocks sharing four rows. A set bit is a zero amplitude."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

if not __debug__:
    raise RuntimeError("Enable Python assertions")

I = range(4)
FULL = 15


def size(x):
    return bin(x).count("1")


def weight(cols):
    return sum(map(size, cols))


def rows(cols):
    return tuple(sum(1 << j for j, c in enumerate(cols) if c >> i & 1) for i in I)


def valid(cols):
    return FULL not in rows(cols) and all(
        size(a & b) < 2 for a, b in combinations(cols, 2)
    )


MAPS = [
    [sum(1 << p[i] for i in I if x >> i & 1) for x in range(16)]
    for p in permutations(I)
]


def canonical(a, b):
    for m in MAPS:
        x, y = (tuple(sorted(m[c] for c in g)) for g in (a, b))
        if (min(x, y), max(x, y)) < (a, b):
            return False
    return True


def matched(a, b):
    x, y = rows(a), rows(b)
    if any(size(u) == size(v) == 3 for u, v in zip(x, y)):
        return False  # one answer cannot force replies in both groups
    for g, other in ((a, y), (b, x)):
        for c in g:
            if size(c) == 3:
                i = (FULL ^ c).bit_length() - 1
                if size(other[i]) == 3:
                    return False  # nonreciprocal chain
    return True


def dense(groups):
    for a, b in combinations_with_replacement(groups, 2):
        if weight(a) + weight(b) < 13:
            continue
        if any(size(u & v) > 1 for u in a for v in b):
            continue
        x, y = rows(a), rows(b)
        if any(
            {size(x[i] | x[j]), size(y[i] | y[j])} == {3, 4}
            for i, j in combinations(I, 2)
        ):
            continue
        if matched(a, b) and canonical(a, b):
            assert weight(a) + weight(b) == 13
            yield a, b


def singles(g):
    return [x for x in g if size(x) == 1]


def classify(a, b):
    triples = [c for c in a + b if size(c) == 3]
    if not triples:
        assert sum(size(c) == 2 for c in a + b) >= 5
        assert (a + b).count(0) <= 1
        x, y = singles(a), singles(b)
        assert len(x + y) <= 3
        if set(x) & set(y):
            return "shared singleton"
        if len(set(x + y)) != len(x + y):
            return "real center, repeated singleton"
        return "all real"

    assert len(triples) == 1
    u = FULL ^ triples[0]
    double = [[u ^ c for c in g if size(c) == 2] for g in (a, b)]
    assert set(double[0] + double[1]) == {1, 2, 4, 8} - {u}
    assert 0 not in a + b
    plane = [[c for c in singles(g) if c != u] for g in (a, b)]
    if u not in a + b:
        # Every positive line coefficient must occur at both inputs.
        lines = [set(d + p) for d, p in zip(double, plane)]
        if lines[0] != lines[1]:
            return "plane mismatch"
    if u in a and u in b:
        return "unit on both lists of singleton hits"
    if all(len(set(v)) >= 2 for v in plane):
        return "two mixed directions on both lists"
    return "real center, unit effect"


def unforced(g):
    return all(size(x) <= 2 for x in g + rows(g))


def propagation(g):
    """Sufficient to propagate from a real center with no unit effect."""
    return weight(g) >= 5 and unforced(g) and len(set(singles(g))) == len(singles(g))


def identities():
    # The trace numerator in the (u, v) basis is
    # b*A + a*D - 2*Re(conj(h)*C), h = x + i*y. All substituted
    # polynomials below have degree at most two in each variable.
    for a, b, x, y in product((-1, 0, 1), repeat=4):
        A, D, cr, ci = 2 * (x*x + y*y), 0, b*x, b*y
        assert b*A + a*D - 2 * (x*cr + y*ci) == 0
        # Orthogonal branch. Use x for epsilon and y for the slope.
        A, D, cr, ci = a*x, -b*x, 1, y
        assert b*A + a*D == 0
        # Values of Re((1+i*k)(x+i*y)) at k=a and k=b.
        assert (x - a*y) - (x - b*y) == (b - a)*y

    # Each triangle is a signed flow on six unoriented edges.
    edges = list(combinations(I, 2))
    triangles = []
    for i in I:
        j, k, l = (x for x in I if x != i)
        triangle = {(j, k): 1, (k, l): 1, (j, l): -1}
        t = [triangle.get(e, 0) for e in edges]
        for r in I:
            assert sum(v * ((p == r) - (q == r)) for v, (p, q)
                       in zip(t, edges)) == 0
        triangles.append(t)
    for group in combinations(triangles, 3):
        for i, t in enumerate(group):
            assert any(t[j] and all(u[j] == 0 for k, u in enumerate(group)
                                    if k != i) for j in range(6))
    # If two partners each have three witnesses, two inputs must be shared.
    for x, y in product(range(16), repeat=2):
        if size(x) == size(y) == 3:
            assert size(x & y) >= 2
    print("PASS traceless separators, triple witnesses and triangle independence")


def check():
    identities()
    groups = [g for g in combinations_with_replacement(range(15), 4) if valid(g)]
    assert len(groups) == 948
    for g in groups:
        if propagation(g):
            assert g.count(0) <= 1
            if 0 in g:
                assert len(singles(g)) <= 1
            else:
                assert len(singles(g)) <= 3
        if unforced(g) and weight(g) >= 7:
            assert propagation(g) and propagation(rows(g))
            for v in (g, rows(g)):
                assert sum(size(x) == 2 for x in v) == weight(g) - 4
                assert not any(all(x & (1 << i) for x in v if size(x) == 2) for i in I)
    totals = Counter()
    plain = 0
    for a, b in dense(groups):
        kind = classify(a, b)
        totals[kind] += 1
        if kind == "plane mismatch":
            print("Excluded masks", a, b)
        if unforced(a) and unforced(b):
            assert kind == "all real"
            plain += 1
    assert totals == {
        "plane mismatch": 7,
        "all real": 27,
        "real center, repeated singleton": 7,
        "real center, unit effect": 19,
        "shared singleton": 5,
        "unit on both lists of singleton hits": 2,
        "two mixed directions on both lists": 1,
    }
    assert plain == 8
    print("PASS 68 dense shapes, 7 excluded, 53 force a real center")
    print("PASS", plain, "unforced shapes, all three inputs real with G")


if __name__ == "__main__":
    check()
