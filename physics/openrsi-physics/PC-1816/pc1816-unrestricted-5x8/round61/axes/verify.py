"""Rational checks for the affine coverage bound and the incidence rules."""

from fractions import Fraction as F
from math import isqrt
from itertools import product, permutations

if not __debug__:
    raise RuntimeError("Enable assertion checks")

U = F(141, 8000)
R = F(188, 1000)
B = F(972, 1000)
C = F(907, 100000)
S = F(36, 1000)
SCALE = 10**12


def sqrt_up(t):
    assert t >= 0
    return F(isqrt(t.numerator * SCALE * SCALE // t.denominator) + 1, SCALE)


def near(l, h):
    return max(0, l, -h)


def lower(z, k):
    assert 0 < k < z <= 1
    return z + k - 2 * z * k - 2 * sqrt_up(z * (1 - z) * k * (1 - k))


def invalid(a, b, x, y):
    # a,b bound 3g-1. x,y bound the squared maximum overlap.
    g = (1 + a) / 3
    if y < g:
        return True
    x = max(g, x)
    e = near(a, b) ** 2
    if e > 2 * U:
        return True
    f0, f1 = 3 * x - 1, 3 * y - 1
    h = (
        2
        + min(a * f0, a * f1, b * f0, b * f1)
        - sqrt_up((2 * U - e) * (4 - near(f0, f1) ** 2))
    ) / 6
    k = C + S * b
    M = lower(x, k)
    Z = min(F(1, 4), lower(g, k))
    return M + max(1, 3 - 4 * M) * Z + h > 1


def cover():
    assert R * R > 2 * U and C - S * R > 0 and C + S * R < (1 - R) / 3
    work = [(-R, R, (1 - R) / 3, F(1), 0)]
    n = depth = 0
    while work:
        a, b, x, y, t = work.pop()
        if invalid(a, b, x, y):
            n += 1
            depth = max(depth, t)
            continue
        assert t < 60, (a, b, x, y)
        if b - a > y - x:
            v = (a + b) / 2
            work.extend([(a, v, x, y, t + 1), (v, b, x, y, t + 1)])
        else:
            v = (x + y) / 2
            work.extend([(a, b, x, v, t + 1), (a, b, v, y, t + 1)])
    print("PASS affine coverage,", n, "terminal boxes, depth", depth)


def cone():
    # Use a univariate interval bound for the quadratic discriminant.
    assert 2 * S * B * (1 + R) < 1
    n = 0
    work = [(-R, R, 0)]
    while work:
        a, b, t = work.pop()
        q = 3 * U / 2 - F(3, 4) * near(a, b) ** 2
        if q * (1 / (B * (1 + a)) - 2 * S) ** 2 < 4 * (C + S * a) * (1 + C - S * R):
            n += 1
            continue
        assert t < 30
        c = (a + b) / 2
        work.extend([(a, c, t + 1), (c, b, t + 1)])
    print("PASS concentration discriminant,", n, "intervals")


def blocks():
    # Principal 2x2 matrices and their standardized off-diagonal.
    r = 3 * U / (2 - U)
    assert r < B * (1 - B) and B > F(1, 2)
    assert B * (1 - R) > (1 - B) * (1 + R)
    # 6(v-1)^2+2d^2 <= 3U implies d^2/v^2<=r.
    # (3+r)v^2 - 6v + 3-3U/2 >=0
    assert (3 + r) * (3 - 3 * U / 2) == 9
    rows = list(range(3))
    n = [0] * 7
    for bits in product([0, 1], repeat=9):
        # 1 is compatible
        m = [bits[3 * i : 3 * i + 3] for i in rows]
        if not any(all(m[i][p[i]] for i in rows) for p in permutations(rows)):
            continue
        marks = {
            (i, j)
            for i, j in product(rows, repeat=2)
            if m[i][j] and (sum(m[i]) == 1 or sum(m[k][j] for k in rows) == 1)
        }
        zeros = 9 - sum(bits)
        if zeros == 3 and not marks:
            assert all(sum(m[i]) == 2 and sum(m[j][i] for j in rows) == 2 for i in rows)
            marks = set(
                enumerate(
                    next(p for p in permutations(rows) if all(m[i][p[i]] for i in rows))
                )
            )
        assert len({i for i, j in marks}) == len({j for i, j in marks}) == len(marks)
        if zeros >= 3:
            assert len(marks) >= 1
        if zeros >= 4 and len(marks) == 1:
            assert zeros == 4 and all(
                sum(m[i]) == 1 and sum(m[k][j] for k in rows) == 1 for i, j in marks
            )
        n[zeros] += 1
    print("PASS invertible-support patterns by zero count", n)


if __name__ == "__main__":
    cover()
    cone()
    blocks()
