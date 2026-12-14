"""Extend the comparison in THREE_JACOBI.md down to the order-three disk cutoff."""

from three_bound import b, m, beta, cb, E, N, L, y, kernel
from odd_extend_bounds import Q, root, up, low

if not __debug__:
    raise RuntimeError("Enable assertions.")

r = Q(1, 10000)
eps = b * b * r
d = r * (1 + Q("1.01") ** 2 * 84 / (36 * E))
offset = d * 36 * E * b * root(13) / N


def inputs():
    assert eps < Q(1, 10**6)
    assert b == Q(5, 59) and E == 3 * cb and E > 6
    a = 1 - b * cb
    assert (1 - b) / b * (
        (1 - a) * (32 / (3 * Q("3.14") ** 2) - 1) / (1 + low(a)) ** 2 + eps / (1 - a)
    ) < Q(".06")
    assert 1 / (1 - eps / 3) - 1 < eps / 2 and 1 / (1 - eps) - 1 < Q("1.01") * eps
    assert 1 + 4 * m * b * r / beta < Q("1.01")
    assert 120 * Q("1.01") ** 2 * eps < Q(".002")
    assert 1 - 1 / E > Q(".84")
    assert 2 * beta < 6 - 4 * m / (2 * (1 - m)) < Q("5.13")
    assert 6 * cb < 16 and 21 * cb < Q("7.3") ** 2 and 30 * cb < Q("8.8") ** 2
    assert 1 / (1 - b) * cb < Q("1.6") ** 2
    v = 51 * b / 10
    assert 1 + v + v * v / (2 * (1 - v / 3)) < Q("1.55")
    assert Q("1.55") * cb < Q("1.85") ** 2
    assert d < Q(".02") ** 2
    assert root(3) * cb * b < Q(".33") and root(13) * cb * b < Q(".68")
    assert root(13) * Q("5.13") < Q("18.6") and E < Q("6.57")
    assert (1 - b) * (42 + 2 * root(42)) / low(3) < 30
    assert 42 * (1 - b) < 39 and b < Q(".085")
    assert root(3) < Q("1.74") and root(13) < Q("3.61")


def solve(c):
    return up((c + root(c * c + 4 * d)) / 2)


def main():
    inputs()
    z = solve(L * root(13 * cb / (1 - b)))
    assert z < Q(".55")
    for _ in range(6):
        q = kernel(z)
        assert 1 - q * z > 0
        t = (1 + q * z) / max(Q(".70"), 1 - q * z)
        z = solve(L * root(cb * (t + 13 * Q("1.6") * b * z)))
    assert z < Q(".196")
    print("PASS shifted Jacobi and six Cauchy updates, sigma <", z)
    for _ in range(4):
        q = kernel(z)
        h = 1 - q * z
        assert h > 0 and 42 > 2 / h
        M = up((1 + q * z) / h)
        aa = up(root((1 - b) ** 2 * Q("1.55") * cb + q * q + 2 * q * z) / h)
        g = up(root(Q(2, 3) * M**3) * aa)
        u = up((6 * root(13) / h + Q("7.3") * g * root(42 * M)) / (42 - 2 / h))
        w = y - Q(".4") * u
        assert w > 0
        c = up(E / (15 * w))
        clip = 3 * b * c * root(13)
        assert 0 < clip < 1 and 30 * c * w > E
        C = 1 + clip / (3 * (1 - clip))
        cost = 15 * c * c * M * C
        z = up(root((cost + 30 * c * offset) / (30 * c * w - E)))
        print("Dual test, sigma <", z)
    assert z < Q(".09")
    print("PASS order 3, shift 1e-4, sigma < .09")


if __name__ == "__main__":
    main()
