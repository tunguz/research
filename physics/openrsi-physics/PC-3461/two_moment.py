"""Verify the order-two enlargement proved in TWO_MOMENT.md."""

from fractions import Fraction as F

import sympy as sy

import two_disk as disk
import verify_order_two as matrix
from odd_extend_bounds import low, root
from odd_extend_jets import frac
from odd_maximum import A, ONE, P, Q, X, ZERO, mean, solve_polynomial

if not __debug__:
    raise RuntimeError("Enable assertions.")

b, m, q = map(frac, (disk.b, disk.m, disk.q))
cb = (5 + 4 * b) / ((2 + b) * (1 + 2 * b))
kappa = 4 * m * b / (2 - 4 * m)
eps = F(1, 80)
delta = eps * b * b
minimum = F(".0021")
cutoff = frac(disk.seed) * (1 - delta)


def positive(poly):
    x = matrix.x
    p = sy.Poly(poly, x)
    assert p.eval(0) > 0 and p.count_roots(-1, 1) == 0


def phase():
    assert cutoff == F(332173981728, 7984925229121) > F(26, 625)
    assert eps / (1 - delta) < 3 * cb * minimum
    assert (1 + kappa * minimum) / (1 - delta) < F("1.001")
    assert (1 + delta / 2) ** 3 * (1 - delta) > 1
    a = 1 - b * cb
    variance = 32 / (3 * F("3.14") ** 2) - 1
    assert variance < F(1, 12)
    assert q / b * ((1 - a) * variance / (1 + low(a)) ** 2 + delta / (1 - a)) < F(".05")
    assert F(float(".00610")) > b / 20
    x, j = matrix.x, matrix.jj
    positive(j - 24)
    positive(sy.Rational("55.1") - j)
    assert F("55.1") * F("1.001") < 56
    avg = sy.integrate(j, (x, 0, 1))
    assert avg == sy.Rational(63104, 1925) < sy.Rational("32.79")
    d = 1 - x * x
    g = sy.integrate(j - avg, x)
    assert g.subs(x, -1) == g.subs(x, 1) == 0
    r = -sy.Rational(493, 371263200) * (
        60025 * x**8 - 279100 * x**6 + 253374 * x**4 - 955180 * x**2 - 7462991
    )
    assert sy.expand(d * (d * r.diff(x) - x * r) - g) == 0
    positive(r)
    positive(10 - d * r)
    assert F(4 * 1001 + 2000, 3000) < F("2.01")
    assert 40 * F(".001") < F(".041")
    assert disk.windows == [
        (F(".75"), None, None),
        (F(5), ".032", "1.125"),
        (F(12), ".013", ".39"),
    ]
    print("PASS order-two phase kernel and initial bounds", flush=True)


def entropy(s, h, a, B, n):
    U = 3 * b * h + root(96 * s / 11)
    assert U < 1 and (1 - U / 128) ** -128 < a < B**2
    y = sy.Symbol("Y")
    z, c = sy.Rational(a), sy.Rational(B)
    poly = sy.Poly(c * (y**2 - z) ** 2 - 3 * z * z * (y - 1) ** 2 * (y - c), y)
    assert poly.count_roots(c, sy.oo) == 0
    assert s * B / (3 * b * b) < n * n


def step(row, C, h, a, B, n, H, xi, w, target):
    d = disk.windows[row][0]
    C, h, a, B, n, H, xi, w, target = map(F, (C, h, a, B, n, H, xi, w, target))
    assert C > d and 3 * cb > eps * kappa
    assert minimum < h and (C / d - 1) * eps < h * (3 * cb - eps * kappa)
    s = C * delta / d
    entropy(s, h, a, B, n)
    center = 1 - q * h
    width = q * n / low(3)
    assert center > width
    assert (
        F(".75") / low(center - width) + F(".25") / low(center + width)
    ) ** 2 * H < 1
    assert (center + width) / (center - width) < xi**2
    assert (
        width / (center - width) + xi - 1 + F(22, 7) * (root(xi) - 1) / (low(xi) + 1)
        < w
    )
    new = (
        F("32.79")
        + 10 * (F(1, 21) + q * (h + n) / (2 * H))
        + F(".041")
        + 16 * root(F("2.01") * s)
    )
    assert new < target
    print(
        "PASS weight",
        d,
        "incoming moment",
        C,
        "norm below",
        n,
        "new moment below",
        target,
        flush=True,
    )
    return b * (1 - H), w


def entrance():
    step(
        0,
        "56",
        ".1477",
        "1.4959",
        "1.2381",
        ".6207",
        ".6546",
        "1.4604",
        "1.324",
        "41.2",
    )
    step(
        0,
        "41.2",
        ".1082",
        "1.403",
        "1.1935",
        ".5227",
        ".7321",
        "1.3521",
        "1.003",
        "39.4",
    )
    z, w = step(
        0,
        "39.4",
        ".1034",
        "1.3913",
        "1.1886",
        ".5101",
        ".7415",
        "1.3398",
        ".967",
        "39.4",
    )
    assert z < F(float(disk.windows[1][1])) and w < F(float(disk.windows[1][2]))
    z, w = step(
        1,
        "39.4",
        ".0138",
        "1.1255",
        "1.0619",
        ".1868",
        ".9354",
        "1.101",
        ".283",
        "35.2",
    )
    assert z < F(float(disk.windows[2][1])) and w < F(float(disk.windows[2][2]))
    step(
        2,
        "35.2",
        ".0039",
        "1.073",
        "1.0369",
        ".1126",
        ".9661",
        "1.0591",
        ".166",
        "34.4",
    )
    n, h = F(".113"), F(".004")
    assert disk.R > n and disk.H > h
    d = 1 - F("3.58") * n - F("2.88") * h
    assert d > 0
    v = F("1.26") * n / d
    den = 1 - b * (h + F("2.35") * n * root(1 + v * v))
    assert v < disk.V and den > 0
    assert n * (F(".95") * n + (F("4.67") * n + F("2.81") * h) * v) < disk.B * den
    print("PASS real capture inside the order-two chart", flush=True)


def mean_ray(tilt, degree):
    """Keep the mean from the order-two actual-coordinate recurrence."""
    p = disk.p0
    b, m, q = disk.b, disk.m, disk.q
    E, W, D = [ZERO], [p], [ZERO]
    means = [Q(0)]
    for n in range(1, degree + 1):
        third = W[n - 1] + b * sum((E[i] * W[n - 1 - i] for i in range(1, n)), ZERO)
        second = -(
            W[n - 1][1]
            + sum(
                D[i][0] * W[n - 1 - i][1] + 3 * D[i][1] * W[n - 1 - i][0]
                for i in range(1, n)
            )
        ) / Q(24)
        v = third.integral().integral().integral() + X * X * second / 2
        v += X * ((tilt if n == 1 else 0) - 3 * mean(v * X)) - mean(v)
        E.append(v)
        D.append(disk.rfrom(v))
        src = sum(
            (
                D[i] * W[n - i].derivative().derivative()
                + 4 * D[i].derivative() * W[n - i].derivative()
                + 28 * m * E[i] * W[n - i]
                for i in range(1, n + 1)
            ),
            ZERO,
        )
        w, t = solve_polynomial(-src, 2, 8, A**3, p)
        E[n] += t / 24
        D[n] -= q * A * t / 24
        assert mean(E[n]) == t / 24 and mean(E[n] * P.legendre_p(5)) == (
            Q(1, 11) if n == 1 else 0
        )
        means.append(t / 24)
        corr = sum((E[i] * W[n - i] for i in range(1, n + 1)), ZERO)
        W.append(w - b * p * mean(A**3 * p * corr) / mean(A**3 * p**2))
    return means


def negative_mean():
    order = 26
    rays = [mean_ray(i, order) for i in range(order + 1)]
    norms = {}
    for k in range(1, order + 1):
        if k % 2:
            assert all(not row[k] for row in rays)
            continue
        out, base = ZERO, ONE
        for i in range(k + 1):
            out += (rays[i][k] - out(i)) * base / base(i)
            base *= P([-i, 1])
        assert all(out(i) == row[k] for i, row in enumerate(rays))
        if k == 2:
            ss, sz, zz = -3 * frac(out[2]), frac(out[1]), -11 * frac(out[0])
            a = F(".085")
            assert ss > a and (ss - a) * (zz - a) > 33 * sz**2 / 4
        norms[k] = sum(
            abs(frac(out[j])) * root(3**j * 11 ** (k - j)) for j in range(k + 1)
        )
    assert disk.R == F(".135") and disk.H == F(".044")
    assert sum(val * disk.R**k for k, val in norms.items()) < F(".007")
    r = F(".113")
    loss = sum(val * r ** (k - 2) for k, val in norms.items() if k >= 4)
    loss += F(".051") * (r / disk.R) ** (order + 1) / r**2
    assert loss < F(".05")
    entropy(F("1.001") * delta, minimum, F("1.042"), F("1.0218"), F(".0653"))
    print(
        "PASS degree-26 mean negative away from zero, final norm below .0653",
        flush=True,
    )


def geometry():
    r = F(".058")
    norms = [{}, {}]
    for f, k, co in disk.jets(44):
        if k == 1:
            assert co == [0, -2 * q / 3] and low(3) * abs(co[1]) > 1
        if k == 2:
            zz, sz, ss = -11 * co[0], -co[1], -3 * co[2]
            assert 4 < ss < 17 and sz < 0
            assert all((ss - c) * (zz - c) > 33 * sz * sz / 4 for c in [4, 17])
        norms[f][k] = sum(abs(v) * root(3**i * 11 ** (k - i)) for i, v in enumerate(co))
    for f, row in enumerate(norms):
        assert set(row) == set(range(1 if f else 2, 45, 2))
        assert sum(v * disk.R**k for k, v in row.items()) < (F(".5") if f else 1)
        tail = 1 if f else 10**8 + 1
        if not f:
            s = F(".075")
            extra = (
                sum(v * s ** (k - 2) for k, v in row.items() if k > 2)
                + tail * (s / disk.R) ** 45 / s**2
            )
            assert extra < F(".2") and F("3.8") * r**2 > eps
        e = F(".002")
        drift = sum(k * (k - 1) * v * r ** (k - 2) for k, v in row.items() if k >= 3)
        drift += 2 * tail * ((r + e) / disk.R) ** 45 / e**2
        assert drift < (F(".1") if f else F(".53"))
    assert 1 - F(".1") * r > F(".99")
    assert 7 / (35 * r) > F(".1") / F(".99")
    print("PASS degree-44 curvature and slope counts on radius .058", flush=True)


if __name__ == "__main__":
    phase()
    entrance()
    negative_mean()
    disk.operators()
    disk.chart()
    disk.replay()
    geometry()
    print("PASS order-two angular and slope diagram down to K =", cutoff)
