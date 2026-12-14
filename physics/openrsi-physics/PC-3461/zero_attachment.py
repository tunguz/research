"""Exact order-zero estimates. See ZERO_ATTACHMENT.md."""

from fractions import Fraction as D
from math import factorial
from functools import lru_cache
from odd_maximum import A, X, P, Q, mean
from odd_extend_jets import frac
from odd_extend_bounds import root, low

if not __debug__:
    raise RuntimeError("Enable assertions.")

b = Q(5, 14)
q = 1 - b
m = q / 3


@lru_cache(None)
def p(i, s):
    r = P.legendre_p(i)
    for _ in range(s):
        r = r.derivative()
    return r


def scale(i, s):
    return D((2 * i + 1) * factorial(i - s), factorial(i + s))


@lru_cache(None)
def nu(i):
    if i == 0:
        return P([-q])
    if i == 1:
        return -q * X / 3
    return 2 * q * A * p(i, 2) * factorial(i - 2) / factorial(i + 2)


def tensor(i, j, k):
    """Exact coefficient and squared normalization, i=output."""
    c = i * (i + 1) - 6
    factor = scale(j, 0) * scale(k, 3)
    f = t = Q(0)
    if i == 2:
        t = -2 * mean(A**3 * p(2, 2) * nu(j).derivative() * p(k, 3)) / 6
        return f, t, Q(0), factor * scale(2, 2) * 30
    factor *= scale(i, 3)
    ew = mean(A**3 * p(i, 3) * p(j, 0) * p(k, 3))
    raw = mean(
        A**3
        * (
            (c * nu(j) - 6 * b * p(j, 0)) * p(i, 3)
            - 2 * c * nu(j).derivative() * p(i, 2)
        )
        * p(k, 3)
    )
    h = Q(0)
    if i == 3:
        h = -raw / 6
        return f, t, h, factor
    f = raw / (6 - c)
    return f, f + b * ew, h, factor


def constants():
    q0 = frac(q)
    v0 = q0 / low(3)
    v1 = 2 * v0
    vals = [[], []]
    for i in range(4, 151):
        lam = i * (i + 1)
        c = lam - 6
        gap = abs(lam - 12)
        r = root(D(720, factorial(i + 3) // factorial(i - 3)))
        for z, mul, w in [(0, D(1), 6), (1, r, c)]:
            vals[z].append(
                (
                    mul * c / gap,
                    mul * 2 * root(c) / gap,
                    mul**2 * w**2 * frac(b) ** 2 * D(2 * i + 1, 2 * gap**2),
                )
            )
        assert (c * q0 + 6 * frac(b)) / gap < D("1.4")
        assert r * c / gap < D(".67")
    # For i>150, gap>=i², c/gap<1.001, 720/k_i3² < 28²/i^6.
    assert 720 * 151**6 < 28**2 * (151**2 - 9) ** 3
    assert D(6, 151**2) < D(".001") and 28 * D("1.001") / 151 < 1
    # Either gamma*a<=6, so the squared summand is at most 10/i³.
    assert 36 * frac(b) ** 2 * D(303, 302) < 10
    for z, val in enumerate(vals):
        u, v, e = zip(*val)
        assert max(u) > D(".01" if z else "1.001") and max(v) > D(".02")
        a = v0 * max(u) + v1 * max(v) + root(sum(e) + D(5, 150**2))
        if z == 0:
            assert a < D("2.05")
        else:
            assert a * a + (2 * root(30) * v1 / 6) ** 2 < D("1.74") ** 2
    # The two degree-three scalar rows, after h is eliminated.
    p0 = root(D(35, 16))
    C = q0 * root(11) / 3
    assert C + frac(b) * p0 < D("1.24")
    assert frac(b) * (C + q0 * p0) < D(".6")
    assert D(35, 16) * frac(mean(A**3)) == 1
    assert D(35, 16) ** 2 * frac(mean(A**6)) - 1 < D(".8") ** 2
    assert D(35, 16) * frac(mean(A**2 * X**2)) == D(1, 6)
    # The identity D(N,p) = R_3(N,p) uses
    # <A³[(A nu)''/2 + nu - 2x nu']> = 0 by parts twice.
    assert (
        A * (A**3).derivative().derivative() / 2 + A**3 + (2 * X * A**3).derivative()
        == 0
    )

    F, T = {}, {}
    for j in range(21):
        assert (A * nu(j)).derivative().derivative() == 2 * q * p(j, 0)
    for i in range(2, 17):
        for j in range(1, 21):
            for k in range(3, 21) if j in (1, 3) else [3]:
                f, t, _, mul = tensor(i, j, k)
                F[i, j, k] = root(frac(f) ** 2 * mul)
                r2 = D(720 * factorial(i - 3), factorial(i + 3)) if i >= 3 else 1
                T[i, j, k] = root(frac(t) ** 2 * mul * r2)
    assert D(300, 294) < D("1.021") and 2 * root(300) / 294 < D(".118")
    assert root(D(720 * factorial(14), factorial(20))) < D(".006")
    for z, coef in enumerate([F, T]):

        def tail(a0, a1, e):
            return (D(".006") if z else 1) * (
                D("1.021") * a0
                + D(".118") * a1
                + (D("1.021") if z else D(6, 294)) * frac(b) * e
            )

        # Only j>=14 contributes to rows i>=17 for k=3.
        lp = sum(coef[i, j, 3] ** 2 for i in range(2, 17) for j in range(1, 21))
        hp = tail(2 * q0 * p0 / low(210 * 208), v1, p0)
        assert lp + hp * hp < D(".91" if z else ".86") ** 2
        hv = tail(v0, v1, root(7))
        lv = 0
        for j in (1, 3):
            rows = [sum(coef[i, j, k] for k in range(4, 21)) for i in range(2, 17)]
            cols = [sum(coef[i, j, k] for i in range(2, 17)) for k in range(4, 21)]
            lv += max(rows) * max(cols) + hv * hv
        assert lv < D(".43" if z else ".98") ** 2
    print("PASS order-zero operators, scalar normalization, high modes")


def chart():
    R, B, V, N, H = map(D, (".197", ".068", ".423", ".209", ".165"))
    assert R**2 + B**2 < N**2
    assert D(".8") * B + D("1.24") * N * V < H
    assert D(".86") * N + (D(".98") * R + D("2.05") * B + D("1.4") * H) * V < V
    den = 1 - D(".6") * N * V
    assert den > 0
    t = D(".91") * N + (D(".43") * R + D("1.74") * B + D(".67") * H) * V
    assert R * t < den * B
    q0 = frac(q)
    assert q0 * (H + N / low(3)) < D(".19")
    slope = 3 * R * root(1 + V**2) / den
    assert H + root(8) * N + slope * (1 + 2 * frac(b)) < 2
    assert 2 * frac(b) < 1
    print("PASS chart and positivity of the warp")


def capture():
    n = D(".196")
    q0 = frac(q)
    assert n * frac(m * b) == D(3, 200)
    assert q0 / low(3) < D(".372") and 2 * q0 / low(3) < D(".743")
    assert D(35, 16) ** 2 * frac(mean(A**4)) < D("1.4") ** 2
    h = D(".8") * n + D("1.5") * (q0 * root(8) + D(".372")) * n * D("1.4")
    assert h < D("1.06")
    lower = 1 - D("1.06") * q0 - D(".372") * n
    assert lower > 0 and D(".8") * n + D(3, 8) * (D(".743") * n) ** 2 / lower < D(".19")

    def vbound(a, c):
        d = (
            1
            - min(D("2.05") * n, D(".98") * n + D("2.05") * c)
            - D("1.4") * min(a, D(".19"))
        )
        assert d > 0
        return D(".86") * n / d

    c = n
    v = vbound(D(".19"), c)
    a = D(".8") * c + D("1.24") * n * v
    for _ in range(3):
        d = 1 - D(".6") * n * v
        assert d > 0
        t = (
            D(".91") * n
            + (min(D("1.74") * n, D(".43") * n + D("1.74") * c) + D(".67") * a) * v
        )
        c = min(c, n * t / d)
        a = min(a, D(".8") * c + D("1.24") * n * v)
        v = min(v, vbound(a, c))
    assert c < D(".066") and v < D(".366")
    print("PASS capture at sd(G) <= 3/200")


def angular():
    # Uses the unchanged order-zero interval certificate of LOW_EVEN.md.
    from hashlib import sha256
    import low_even

    assert sha256(low_even.source(0).encode()).hexdigest() == (
        "5e219ce0c4d92b041b2e734d499a9aca011cc31a0d31fba15acfd8042f2704e3"
    )
    eps = D(1, 18000)
    a = D(19, 44)
    assert a == frac(2 * m / 3 / (1 - m) + 2 * m / 3 / (1 - 2 * m))
    assert (1 - eps / 2) ** 3 < 1 - eps
    tau = eps / (2 * (1 - a) - eps)
    inv = (1 + a * tau) / (1 - eps / 2)
    assert (1 - 8 * frac(m) / (3 * inv)) / frac(b) < D("1.2001")
    assert (1 + D(3, 4) * tau) / (1 - eps) < D("1.0001")
    j = Q(8 * 77, 7 * 1250) * (5 + 45 * X**2 + 15 * X**4 - X**6)
    avg = frac(mean(j))
    assert avg == D(1408, 875)
    assert frac(mean(j**2)) - avg**2 < D("1.45")
    assert max(frac(j(1)) - avg, avg - frac(j(0))) < 3
    d, theta = D(1, 32), D(1, 25)
    rho = 3 * eps / (d * theta)
    assert rho < 1
    C = (avg * D("1.0001") + eps * D("1.45") / (2 * d * theta * (1 - rho))) / (
        1 - theta
    )
    assert C < D("1.72")
    assert D("1.72") * eps * frac(m) / (3 * d) < D(3, 200) ** 2
    print("PASS angular capture constants and LOW_EVEN source digest")
    print("Replay the separate interval check with python3 -B low_even.py --order 0")


if __name__ == "__main__":
    constants()
    chart()
    capture()
    angular()
