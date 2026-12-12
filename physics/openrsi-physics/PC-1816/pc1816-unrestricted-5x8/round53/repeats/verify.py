"""Check the polynomial identities in PROOF.md and the final strict signs."""

from fractions import Fraction as Q
from itertools import permutations, product
from collections import Counter


def check(value):
    if not value:
        raise ArithmeticError("identity failed")


def check_cycles():
    # Products of two different pairings have one alternating four-cycle.
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    kinds = Counter()
    for i, p in enumerate(pairs):
        for q in pairs[:i]:
            edges = {frozenset(x) for x in p + q}
            cycle = next(
                c
                for c in permutations(range(4))
                if all(frozenset((x, y)) in edges for x, y in zip(c, c[1:] + c[:1]))
            )
            tags = [x // 2 for x in cycle]
            kinds[sum(x != y for x, y in zip(tags, tags[1:] + tags[:1]))] += 1
    check(kinds == {2: 2, 4: 1})


def check_polynomials():
    # A polynomial of individual degree <= d is determined by d+1 distinct
    # values in each coordinate. All checks are on grids, with no tolerance.
    for x, y, a, C, D, F, w in product(range(3), repeat=7):
        e2 = (x - w) * (a + y) + a * y - C - D - F
        trip = (x + y + a - w) * y + (y * y + C + F) - e2
        check(trip == 2 * y * y + 2 * C + D + 2 * F - a * (x - w))
    for x, y, C, D, F, w, z in product(range(3), repeat=7):
        s = Q(x + y, 2)
        a = 1 - 2 * s
        R = Q((x - y) ** 2, 4) + C + Q(3 * (D + F), 4)
        W = Q(w + z, 2)
        left = 2 * y * y + 2 * C + D + 2 * F - a * (x - w)
        right = 2 * x * x + 2 * C + 2 * D + F - a * (y - z)
        check(left + right == 2 * (2 * (s * s + R) - a * (s - W)))
    # Clear denominators of the Schur-complement bound by 4*a*s.
    for s, a, v, h in product(range(5), repeat=4):
        R = v * v + Q(3 * h, 4)
        lhs = (
            4 * a * s * (s * s - v * v)
            - 4 * s * (s + v) * h
            - 2 * (2 * a * s - h) * (s * s - R)
        )
        check(lhs == h * (3 * a * s - 2 * (s * s + R + 2 * v * s)))
    for s, a, R, W in product(range(4), repeat=4):
        A = a * (s - W) - 2 * (s * s + R)
        B = 3 * s * W - s * s + R
        check(3 * s * A + a * B == 2 * s * s * (a - 3 * s) - (6 * s - a) * R)
        check(A + 2 * B == (6 * s - a) * W - s * (4 * s - a))
    for a in range(3):
        s = Q(1 - a, 2)
        check(
            14 * a * (6 * s - a) - 9 * (6 * s - a - s * (4 * s - a))
            == (5 * a - 3) * (12 - 17 * a) / Q(2)
        )


if __name__ == "__main__":
    check_cycles()
    check_polynomials()
    check(6 * 2**4 > 3**4)
    check(6 - 8 * Q(2, 3) > 0 and 12 - 17 * Q(2, 3) > 0)
    check(6 * 9**4 > 14**4)
    print("PASS  repeated-ray identities, 6 * 9^4 - 14^4 =", 6 * 9**4 - 14**4)
