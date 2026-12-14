"""Order-three weighted dual test and global angular bound. See THREE_JACOBI.md."""

from fractions import Fraction as Q
from odd_extend_bounds import root, up, low
from angular_orders import seed, THREE_CEILING

if not __debug__:
    raise RuntimeError("Use assertions.")

b = Q(5, 59)
m = (1 - b) / 3
beta = 2 * (1 - 2 * m)
cb = (5 + 4 * b) / ((2 + b) * (1 + 2 * b))
E = 3 * cb
N = Q(10329600, 1467389)
L = up(N / (low(13) * b * 36 * E))
y = 1 / L - root(13) * cb * b
a = 24 * low(13) * b / N


def kernel(z):
    return up((1 - b) * (z + root(4 * cb * (Q(1, 12) + Q(".4") * b * z))))


def initial():
    assert b == Q(10, 3 * 42 - 8)
    assert cb / (1 - b) < Q("1.6") ** 2 and 21 * cb < Q("7.3") ** 2
    assert 6 - 4 * m / (2 * (1 - m)) < 6
    v = 51 * b / 10
    assert 1 + v + v * v / (2 * (1 - v / 3)) < Q("1.55")
    z = up(L * root(13 * cb / (1 - b)))
    assert z < Q(".55")
    for _ in range(5):
        q = kernel(z)
        assert q * z < 1
        M = up((1 + q * z) / max(Q(".70"), 1 - q * z))
        z = up(L * root(cb * (M + 13 * Q("1.6") * b * z)))
    assert z < Q(".196")
    print("PASS Jacobi and five phase updates, sigma <", z)
    return z


def dual(z, final=False):
    q = kernel(z)
    h = 1 - q * z
    assert h > 0 and 42 > 2 / h
    M = up((1 + q * z) / h)
    A = up(root((1 - b) ** 2 * Q("1.55") * cb + q * q + 2 * q * z) / h)
    g = up(root(Q(2, 3) * M**3) * A)
    u = up((6 * root(13) / h + Q("7.3") * g * root(42 * M)) / (42 - 2 / h))
    w = y - Q(".4") * u
    assert w > 0
    c = up(E / ((30 if final else 15) * w))
    clip = 3 * b * c * root(13)
    assert 0 < clip < 1
    C = 1 + clip / (3 * (1 - clip))
    cost = 15 * c * c * M * C
    if not final:
        assert 30 * c * w > E
        return up(root(cost / (30 * c * w - E)))
    assert 30 * c * w >= E
    shift = cost / (1 + 30 * c * a)
    jmean = 1 - 4 * m * b * z * z / beta
    assert jmean > 0
    gain = b * b * shift / jmean
    assert 0 < gain < 1
    bound = up(1 / (1 - gain))
    print("PASS global multiplier M3/K3 <", bound)
    print("PASS M3 <", up(seed(3) * bound))
    assert bound <= Q("1.000048779385") and up(seed(3) * bound) <= THREE_CEILING


if __name__ == "__main__":
    z = initial()
    for _ in range(4):
        z = dual(z)
        print("Dual test, sigma <", z)
    assert z < Q(".088")
    dual(z, True)
