"""Exact polynomial expansions and scalar inequalities for the filtered-triple proof."""

from collections import Counter
from fractions import Fraction as F
from itertools import count


if not __debug__:
    raise RuntimeError("Enable assertion checks")


class P(dict):
    """Commutative integer polynomials with sorted tuples for monomials."""

    def __init__(self, coeff):
        if isinstance(coeff, int):
            coeff = {(): coeff}
        super().__init__((m, c) for m, c in coeff.items() if c)

    def __add__(self, other):
        out = Counter(self)
        out.update(P(other))
        return P(out)

    __radd__ = __add__

    def __neg__(self):
        return P({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out = Counter()
        for m, c in self.items():
            for n, d in P(other).items():
                out[tuple(sorted(m + n))] += c * d
        return P(out)

    __rmul__ = __mul__


def mat(*args):
    a = args[0]
    for b in args[1:]:
        assert len(a[0]) == len(b)
        a = [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
    return a


def tr(*args):
    a = mat(*args)
    assert len(a) == len(a[0])
    return sum(row[i] for i, row in enumerate(a))


def det2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def det3(a):
    return sum(
        (-1) ** j * c * det2([row[:j] + row[j + 1 :] for row in a[1:]])
        for j, c in enumerate(a[0])
    )


def mixed(a, b, c):
    return (
        tr(a) * tr(b) * tr(c)
        - tr(a) * tr(b, c)
        - tr(b) * tr(a, c)
        - tr(c) * tr(a, b)
        + tr(a, b, c)
        + tr(a, c, b)
    )


def identities():
    ids = count()

    def generic(d):
        return [[P({(next(ids),): 1}) for j in range(d)] for i in range(d)]

    G = generic(3)
    a = G[0][0]
    B = [r[1:] for r in G[1:]]
    L = [G[0][1:]]
    v = [[r[0]] for r in G[1:]]
    Q = [generic(2) for i in range(3)]
    cyc = [(0, 1), (1, 2), (2, 0)]

    def extend(q):
        return [[P(1), P(0), P(0)]] + [[P(0)] + r for r in q]

    M = [mat(G, extend(q)) for q in Q]
    T = sum(tr(Q[i]) * tr(Q[j]) - tr(Q[i], Q[j]) for i, j in cyc)
    assert mixed(*M) == det3(G) * T
    tail = tr(B, Q[0], B, Q[1], B, Q[2])
    assert (
        tr(*M)
        == a * a * a
        + a * sum(tr(L, q, v) for q in Q)
        + sum(tr(L, Q[i], B, Q[j], v) for i, j in cyc)
        + tail
    )
    # Cayley-Hamilton in the rank (2,1,1) case.
    assert mat(B, B) == [
        [tr(B) * B[i][j] - int(i == j) * det2(B) for j in range(2)] for i in range(2)
    ]
    print("PASS block trace, mixed determinant and two-dimensional matrix identities")

    # Mixed coefficient and trace identities for simultaneous filtering.
    from itertools import permutations

    def mixed_columns(mats):
        return sum(
            det3([[mats[p[j]][i][j] for j in range(3)] for i in range(3)])
            for p in permutations(range(3))
        )

    X = [generic(3) for j in range(3)]
    assert mixed_columns(X) == mixed(*X)
    assert mixed(*(mat(G, x) for x in X)) == det3(G) * mixed(*X)
    Id = [[P(int(i == j)) for j in range(3)] for i in range(3)]

    def complement(z):
        return [[Id[i][j] - z[i][j] for j in range(3)] for i in range(3)]

    def with_trace(z, t):
        z = [row.copy() for row in z]
        z[2][2] = P(t) - z[0][0] - z[1][1]
        return z

    a, b, c = [with_trace(x, 1) for x in X]
    r, s, t = map(complement, (a, b, c))
    assert mixed(a, s, Id) == 2 - tr(a, s)
    assert mixed(r, s, t) == 2 - tr(a, b, c) - tr(a, c, b)
    assert tr(r, s, t) == tr(a, b) + tr(b, c) + tr(c, a) - tr(a, b, c)
    print("PASS simultaneous-filter determinant and complement identities")


def comparisons():
    U = F(141, 8000)
    m, M = F(27, 100), F(396, 1000)
    a, b, d = F(302, 1000), F(349, 1000), F(63, 1000)
    assert 3 * m < 1 < 3 * M and 2 * U < min((3 * m - 1) ** 2, (3 * M - 1) ** 2)
    assert a == (1 - M) / 2 and b == (1 - a) / 2 and d == (M - m) / 2
    assert m > M / 2 and b >= a and 5 * M < 2
    # One rank zero, or at least two ranks two.
    assert 4 * m**3 > 2 * F(1, 27)
    assert 4 * (m**3 + m**3) > 4 * F(1, 27)
    assert 4 * (m**3 + 2 * m**3) > 6 * F(1, 27)
    # One rank two and two ranks one.
    assert a > b / 2
    assert 4 * a > 3 * M
    # Three ranks one. Bound the constant, linear and quadratic terms in r.
    assert 4 * a**3 - b**3 / 2 - F(9, 4) * F(1, 27) > F(1, 1000)
    assert ((b + d) ** 3 - b**3) / 3 < F(1, 100)
    assert a**3 > F(27, 1000)
    assert F(1, 100) ** 2 < 4 * F(27, 1000) * F(1, 1000)
    print("PASS all rank cases and strict margins")


def hit_weight():
    m, M = F(27, 100), F(396, 1000)
    a = (1 - M) / 2
    b = (1 - m) / 2

    def h(t):
        return -2 * t / 3 + 2 * t * t + 2 * t**3

    assert F(2, 9) > F(17, 100)
    assert -F(2, 3) + 4 * m + 6 * m * m > 0
    assert 2 * h(a) > F(7, 100)
    assert m > b / 2
    assert 12 * m * m - 3 * b * b > 0
    assert 4 * m**3 - 3 * m * b * b > -F(3, 100)
    assert 4 * m**3 - M**3 / 2 - F(9, 4) / 27 > -F(13, 100)
    print("PASS strict lower bound of 17/10 on the opposite hit weight")


def arbitrary_conditions():
    from itertools import combinations_with_replacement
    from math import prod

    m, M = F(27, 100), F(396, 1000)
    assert -F(2, 3) + 2 * m + 2 * m**2 > 0
    for r in combinations_with_replacement(range(4), 3):
        loss = 9 - sum(r)
        target = F(17, 100) - F(loss, 10)
        if 0 in r:
            assert target < 0
        elif loss <= 2:
            # The separate calculation for a common vector covers these.
            assert min(r) > 0 and 3 - loss > 0
        else:
            if loss == 3:
                assert r in ((1, 2, 3), (2, 2, 2))
                bound = 2 if r == (1, 2, 3) else 2 + F(2, 8)
            else:
                assert prod(r) <= 4
                bound = prod(r)
            assert -(M**3) / 2 - F(bound) / 27 > target
    print("PASS arbitrary contraction rank cases for the 17/10 union bound")


def control():
    # A low-weight direction can evade this particular sign argument.
    a, b = F(272, 1000), F(364, 1000)
    assert a + 2 * b == 1 and 3 * (a * a + 2 * b * b) - 1 < F(141, 8000)
    assert a < (1 - b) / 2
    assert 4 * a**3 - 3 * a * b * b < 0
    print("PASS low-expectation control has the other sign")


if __name__ == "__main__":
    identities()
    comparisons()
    hit_weight()
    arbitrary_conditions()
    control()
