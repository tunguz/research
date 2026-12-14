"""Rational comparisons for the weighted order-five estimates in FIVE_JACOBI.md."""

from fractions import Fraction as Q
from odd_extend_bounds import root, low, up

if not __debug__:
    raise RuntimeError("Use assertions.")

b = Q(5, 104)
m = (1 - b) / 3
alpha, beta = 2 * (1 - m), 2 * (1 - 2 * m)
cb = (4 * b + 5) / ((2 + b) * (1 + 2 * b))
r = Q(1, 10**9)
nl = Q(2910208, 369265)
start = Q(".003")


def inputs(r):
    eps = b * b * r
    assert eps < Q(1, 10**7)
    a = 1 - b * cb
    assert 1 > a > Q(".94") ** 2
    # Phase comparison, including the shift in the inverse mean.
    assert (1 - b) / b * (
        (1 - a) * (32 / (3 * Q("3.14") ** 2) - 1) / (1 + Q(".94")) ** 2 + eps / (1 - a)
    ) < Q(".06")
    assert 1 / (1 - eps / 3) - 1 < eps / 2
    assert 1 / (1 - eps) - 1 < 2 * eps
    assert 1 - 1 / (3 * cb) > Q(".85")
    assert 1 + 4 * m * b * r / beta < Q("1.01")
    assert 2 * 500 * eps * Q("1.01") < Q(".00004")
    assert cb / (1 - b) < Q("1.6") ** 2 and cb > 2
    assert 2 * beta < 6 - 4 * m / alpha < 6
    assert 6 * cb < 4**2 and 30 * cb < Q("8.8") ** 2 and 21 * cb < Q("7.3") ** 2
    a0 = 51 * b / 10
    assert 1 + a0 + a0**2 / (2 * (1 - a0 / 3)) < Q("1.28")
    assert r * 2 * Q("1.01") < 3 * cb * r


def kernel(z):
    return up((1 - b) * (z + root(4 * cb * (Q(1, 12) + Q(".4") * b * z))))


def initial():
    loss = 3 * 115 * cb + 2 * 500 * Q("1.01")
    slope = 3 * 115 * cb - loss * r / start**2
    assert slope > 0
    L = up(nl / (b * low(17) * slope))
    assert L < Q(".04984")
    z = up(L * root(17 * cb / (1 - b)))
    assert z < Q(".33")
    for target in map(Q, (".116", ".090", ".087")):
        q = kernel(z)
        t = up((1 + q * z) / max(Q(".72"), 1 - q * z))
        z = up(L * root(cb * (t + 17 * Q("1.6") * b * z)))
        assert z < target
    print("PASS shifted Jacobi comparison and three updates, sigma < .087")
    return L


def projection(L, z, goal, offset=Q(0)):
    q = kernel(z)
    h = 1 - q * z
    assert h > 0
    t = up((1 + q * z) / h)
    a = up(root((1 - b) ** 2 * Q("1.28") * cb + q**2 + 2 * q * z) / h)
    g = up(root(Q(2, 3) * t**3) * a)
    assert 72 - 2 / h > 0
    u = up((root(17) * 6 / h + Q("7.3") * g * root(72 * t)) / (72 - 2 / h))
    clip = up(Q("8.8") * b * z * root(3 * t**3 + 17 * t))
    assert 0 < clip < 1
    E = up(3 * cb * t * (1 + clip / (3 * (1 - clip))))
    y = 1 / L - root(17) * cb * b
    d = 2 * q * root(t * cb) / h
    a0 = y - Q(".4") * u
    B = 15 * a0**2 - 3 * (y + d) ** 2
    assert a0 > 0 and 15 * a0 > 3 * (y + d) and B > 0
    if offset:
        assert (15 * a0 - 3 * (y + d)) * Q(".01") ** 2 > 12 * offset
    sig = up((root(E / 15) + root(E / 15 + 4 * a0 * offset)) / (2 * a0))
    rad = up((E + (30 * a0 - 6 * (y + d)) * offset) / low(12 * B))
    assert sig < goal
    print("Weighted projection at", z, "bounds sigma and radius by", sig, rad)
    return rad


def main():
    inputs(r)
    L = initial()
    projection(L, Q(".087"), Q(".042"))
    rad = projection(L, Q(".042"), Q(".039"))
    assert rad < Q(".0362") and start * root(
        cb * (1 + kernel(start) * start) / (1 - kernel(start) * start)
    ) < Q(".005")
    print("PASS every candidate satisfies sigma < .039 and parameter radius < .0362")


def wider():
    r = Q(1, 10**5)
    inputs(r)
    loss = 345 * cb + 1010
    offset = up(loss * r * root(17) * b / nl)
    L = up(nl / (345 * cb * low(17) * b))
    assert 345 * cb * Q(".01") ** 2 > loss * r
    assert Q(".01") * root(
        cb * (1 + kernel(Q(".01")) * Q(".01")) / (1 - kernel(Q(".01")) * Q(".01"))
    ) < Q(".016")

    def solve(w):
        return up((w + root(w * w + 4 * loss * r / (345 * cb))) / 2)

    z = solve(L * root(17 * cb / (1 - b)))
    assert z < Q(".33")
    for target in map(Q, (".117", ".091", ".088")):
        q = kernel(z)
        t = up((1 + q * z) / max(Q(".72"), 1 - q * z))
        z = solve(L * root(cb * (t + 17 * Q("1.6") * b * z)))
        assert z < target
    print("PASS full width, Jacobi comparison gives sigma < .088")
    projection(L, Q(".088"), Q(".042"), offset)
    projection(L, Q(".042"), Q(".039"), offset)
    rad = projection(L, Q(".039"), Q(".039"), offset)
    assert rad < Q(".037")
    print("PASS full width, sigma < .039 and parameter radius < .037")


if __name__ == "__main__":
    main()
    wider()
