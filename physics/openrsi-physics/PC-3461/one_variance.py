"""Stronger upper-interval variance bound by the order-one mode test."""

from fractions import Fraction as D

import one_disk as c
from one_capture import A, Q, b, boxes, d, frac, gen, m, mean, root, upper, up

if not __debug__:
    raise RuntimeError("Enable assertions.")

N = D(".175")
H = D(".107")
L = D(".20")


def matrix():
    for i, j, goal in ((3, 3, "6"), (3, 4, "5.19"), (4, 4, "7.52")):
        p, t = c.p(i, 3), c.p(j, 3)
        norm = D(0)
        for k in range(1, i + j + 1):
            pol, v = c.p(k, 0), c.nu(k)
            entry = mean(
                A**3
                * (
                    A * v * p.derivative() * t.derivative()
                    - Q(3, 2) * A * v.derivative() * (p * t).derivative()
                    - 28 * m * pol * p * t
                )
            )
            norm += frac(entry) ** 2 * c.scale(k, 0) * c.scale(i, 3) * c.scale(j, 3)
        assert norm < D(goal) ** 2
    print("PASS linear form on the two-dimensional Jacobi space")


def estimate():
    q = frac(c.q)
    a = D(".467") * N
    assert q * q * N * N < 3 * a * a and D("2.83") ** 2 > 8
    bound = 1 / q
    for step in range(4):
        u = 6 * N - 8 * (1 - q * bound)
        j = D("5.19") * N
        w = D("7.52") * N
        lam = (u + w + root((u - w) ** 2 + 4 * j * j)) / 2
        if step == 0:
            square = 9 * (q * D("2.83") * N + a) * D("2.46")
        else:
            assert 1 - q * bound > a
            square = 9 * a * a / (1 - q * bound - a)
        bound = upper((lam + square) / 14)
    assert bound < H
    assert D("3.05") * N + D("2.21") * H < 1
    v = upper(D("1.08") * N / (1 - D("3.05") * N - D("2.21") * H))
    u = D(".408") * root((N * N + H * H) * (1 + v * v))
    assert frac(b) ** 2 * D(9, 2) < D(".408") ** 2
    assert u < 1 and N / (1 - u) < L and L < D(".25")
    print("PASS mean bound", bound, "mode", v, "radius <", L, flush=True)
    boxes(N=N, H=H, U=u, V=v, L=L, inner=False)


def mean_polynomial():
    E, _ = gen(d)

    def coefficient(i, k):
        return frac(mean(E[i, k]))

    assert 0 < 3 * coefficient(1, 0) < D(".1308") and coefficient(1, 1) == 0
    assert (
        9 * coefficient(2, 0) < -D(".284")
        and coefficient(2, 1) == 0
        and coefficient(2, 2) < 0
    )
    price = sum(
        abs(coefficient(i, k)) * up(D(3) ** (2 * i - k)) * L**i
        for i in range(3, d + 1)
        for k in range(i + 1)
    )
    assert price < D(".002")
    assert D(".1308") ** 2 / (4 * D(".284")) + price + D("2e-18") < D(".0196")
    assert frac(b * m) * N > D(".00906")
    print("PASS upper disk for centered norm <= .175")


if __name__ == "__main__":
    matrix()
    estimate()
    mean_polynomial()
