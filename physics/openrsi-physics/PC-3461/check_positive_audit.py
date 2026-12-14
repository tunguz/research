"""Exact identities and finite regression tests for POSITIVE_AUDIT.md."""

from math import gcd
from sympy import Matrix, cancel, diff, factor, symbols

if not __debug__:
    raise RuntimeError("Enable assertions.")


def zero(value):
    residual = cancel(value)
    if residual != 0:
        raise ArithmeticError(residual)


def matrix_zero(mat):
    for item in mat:
        zero(item)


def base_and_gauge():
    v, r, a, b, d, t, df, ddf = symbols("v r a b d t df ddf")
    xy = Matrix([v, r])

    def metric(c, radius):
        return Matrix([[-c * radius**2, 1], [1, 0]])

    for V, R, k, orientation, potential in [
        (a * v + b, r / a, t, 1, 0),
        (a * v + b, r / a + d, 0, 1, -a * d * v),
        (a * r + b, v / a + d, 0, -1, -v * r - a * d * r),
    ]:
        jac = Matrix([V, R]).jacobian(xy)
        zero(jac.det() - orientation)
        matrix_zero(jac.T * metric(k, R) * jac - metric(k, r))
        matrix_zero(
            Matrix([potential]).jacobian(xy)
            - orientation * Matrix([[r, 0]])
            + Matrix([[R, 0]]) * jac
        )

    # A null-family preserving map with the zero generator fixed.
    jac = Matrix([[df, 0], [-r * ddf / df**2, 1 / df]])
    matrix_zero(
        jac.T * metric(t, r / df) * jac
        - metric(t, r)
        - Matrix([[-2 * r * ddf / df, 0], [0, 0]])
    )
    rate = symbols("rate")
    dz = Matrix([2 * rate / (t * r**2), rate])
    zero((dz.T * metric(t, r) * dz)[0])
    zero((metric(t, r) * dz)[0] + rate)
    # The cocycle for translations in the two flat base directions.
    left = -d * (v + b)
    right = -d * v
    zero(left - right + b * d)
    print("PASS global base maps, gauge potentials and flat translation commutator")


def desitter():
    v, r, k = symbols("v r k", real=True, nonzero=True)
    u = k * r
    x = 1 / k - u * v
    w = v / k - u * v**2 / 2
    zero(2 * u * w + x**2 - 1 / k**2)
    zero(2 * w - v * (1 / k + x))
    jac = Matrix([u, w, x]).jacobian(Matrix([v, r]))
    ambient = Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    matrix_zero(jac.T * ambient * jac - Matrix([[k**2 * r**2, 1], [1, 0]]))
    # Frame transformations, with z = exp(rapidity). The orientation
    # sign of the outer factor reverses the first boost when negative.
    z1, z2 = symbols("z1 z2", positive=True)

    def boost(z, sign):
        c, s = (z + 1 / z) / 2, (z - 1 / z) / 2
        return Matrix([[c, sign * s], [s, sign * c]])

    for i in (-1, 1):
        for j in (-1, 1):
            matrix_zero(boost(z2, j) * boost(z1, i) - boost(z2 * z1**j, i * j))
    print("PASS rotating Nariai chart, inverse, metric and frame composition")


def flat_flow():
    s, x, L = symbols("s x Lambda", positive=True)
    G = 1 + s * x
    A = L * (1 - x**2) * (3 + s * x) / G
    P = 2 * L * (1 - s**2) / G
    square = (1 + s) / (1 - s) * ((3 - s) / (3 + s)) ** 2
    length_sq = 4 * P / diff(A, x) ** 2
    zero(length_sq.subs(x, 1) / length_sq.subs(x, -1) - square)
    radius = (1 - s**2) / L

    def kerr_rate_sq(sign):
        spin = (1 + sign * s) ** 3 / (2 * L)
        return 4 * radius * spin * (1 + L * spin / 4) ** 2 / (radius + spin) ** 4

    zero(factor(kerr_rate_sq(-1) / kerr_rate_sq(1)) - square)
    zero(diff(square, s) / (2 * square) - (3 + 5 * s**2) / ((1 - s**2) * (9 - s**2)))
    print("PASS flat angular flow ratio in both the adapted and Kerr frames")


def lens_labels():
    for p in range(2, 129):
        units = [q for q in range(1, p) if gcd(q, p) == 1]
        for q in units:
            inverse = pow(q, -1, p)
            # q here is in the original Kerr angle order.
            for e1 in (-1, 1):
                for e2 in (-1, 1):
                    adapted = (-e1 * e2 * inverse) % p
                    assert (adapted * e2 * q + e1) % p == 0
                    assert (adapted == -adapted % p) == (p == 2)
                    assert (pow(adapted, -1, p) == -adapted % p) == (
                        (q * q + 1) % p == 0
                    )
                    # Single rotation, either orientation for the idle plane.
                    assert (e1 * e2 * inverse * e2 * q - e1) % p == 0
            # q here is in the adapted frame. A collinear deck element
            # satisfies (j*u, -j*v) = j*u*(1,q) modulo p.
            for u, v in [(1, 1), (4, 3), (7, 5), (13, 4), (25, 18)]:
                first = next(j for j in range(1, p + 1) if (j * v + j * u * q) % p == 0)
                assert first * gcd(p, u * q + v) == p
    print("PASS spin signs, lens congruences and flow periods through order 128")


if __name__ == "__main__":
    base_and_gauge()
    desitter()
    flat_flow()
    lens_labels()
