"""Uniform order-zero chart, curvature and boundary exclusion. See ZERO_DISK.md."""

from odd_maximum import A, X, P, Q, mean, solve_polynomial, ZERO, ONE
from zero_attachment import b, q, m
from odd_extend_jets import frac
from odd_extend_bounds import root, low
from fractions import Fraction as F

seed = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def rfrom(e):
    y = e.integral().integral() * 2 * q
    return y - (y(1) + y(-1)) / 2 - X * (y(1) - y(-1)) / 2


def line(tilt, d, *, with_mean=False, with_fields=False):
    E = [ZERO]
    W = [ONE]
    D = [ZERO]
    for n in range(1, d + 1):
        dd = W[n - 1] + sum((b * E[i] * W[n - 1 - i] for i in range(1, n)), ZERO)
        v = 15 * dd.integral().integral().integral()
        c = -Q(15, 6) * (
            W[n - 1][1]
            + sum(
                D[i][0] * W[n - 1 - i][1] + 3 * D[i][1] * W[n - 1 - i][0]
                for i in range(1, n)
            )
        )
        v += X * X * c / 2
        v = v - mean(v) + X * ((tilt if n == 1 else 0) - 3 * mean(v * X))
        E.append(v)
        D.append(rfrom(v))
        src = sum(
            (
                D[i] * W[n - i].derivative().derivative()
                + 4 * D[i].derivative() * W[n - i].derivative()
                + 6 * E[i] * W[n - i]
                for i in range(1, n + 1)
            ),
            ZERO,
        )
        w, t = solve_polynomial(-src, 0, 8, A**3, ONE)
        E[n] += t / 6
        D[n] -= q * A * t / 6
        corr = sum((E[i] * W[n - i] for i in range(1, n + 1)), ZERO)
        w -= b * mean(A**3 * corr) / mean(A**3)
        W.append(w)
        # Test the undivided jet identity at all x, including its constant.
        transport = A * W[n - 1].derivative() + 3 * A.derivative() * W[n - 1]
        for i in range(1, n):
            transport += (
                D[i] * W[n - 1 - i].derivative() + 3 * D[i].derivative() * W[n - 1 - i]
            )
        assert 15 * transport + 6 * E[n].derivative().derivative() == ZERO
        assert E[n].derivative().derivative().derivative() == 15 * dd
        assert mean(A**3 * (w + b * corr)) == 0
        assert mean(E[n] * P.legendre_p(3)) == (Q(1, 7) if n == 1 else 0)
    g = P([m] + [m * b * h(-1) for h in E[1:]])
    u = P([m * b * h.derivative()(-1) for h in E])
    a = P([2 * b] + [b * h.derivative()(-1) for h in D[1:]])
    ap = P([2 * b] + [-b * h.derivative()(1) for h in D[1:]])
    e = P([Q(0)] + [15 * b * h(-1) for h in W[:d]])
    p = a * u + 2 * g * (1 - g)
    K = 2 * g * p * (-3 * a**3 * e / 10 + 2 * (1 - g) * (p - g))
    # Reconstruct the same conserved value in the opposite orientation.
    gr = P([m] + [m * b * h(1) for h in E[1:]])
    ur = P([-m * b * h.derivative()(1) for h in E])
    er = P([Q(0)] + [-15 * b * h(1) for h in W[:d]])
    pr = ap * ur + 2 * gr * (1 - gr)
    kr = 2 * gr * pr * (-3 * ap**3 * er / 10 + 2 * (1 - gr) * (pr - gr))
    assert K[0] == seed and all(K[i] == kr[i] for i in range(d + 1))
    K = (K / seed - 1) / (b * b)

    def log(y):
        r = [Q(0)]
        for i in range(1, d + 1):
            r.append(
                (y[i] - sum(j * r[j] * y[i - j] for j in range(1, i)) / Q(i)) / y[0]
            )
        return P(r)

    if with_fields:
        return K, log(ap) - log(a), E, W
    if with_mean:
        return K, log(ap) - log(a), P([mean(e) for e in E])
    return K, log(ap) - log(a)


def jets(d, *, with_mean=False):
    vals = [line(i, d, with_mean=with_mean) for i in range(d + 1)]
    for f in range(len(vals[0])):
        for k in range(1, d + 1):
            if k % 2 != f % 2:
                assert all(not v[f][k] for v in vals)
                continue
            out = ZERO
            bas = ONE
            for i in range(k + 1):
                out += (vals[i][f][k] - out(i)) * bas / bas(i)
                bas *= P([-i, 1])
            assert all(out(i) == v[f][k] for i, v in enumerate(vals))
            yield f, k, [frac(out[i]) for i in range(k + 1)]


if not __debug__:
    raise RuntimeError("Enable assertions.")

R = F(".197")
outer = F(".096")
inner = F(".02")
order = 46
B = frac(b)
eps = F(1, 18000) / B**2


def analytic():
    # Capture in the plane of the first and third coefficients.
    H, N, V, C = map(F, (".165", ".209", ".423", ".068"))
    assert F("1.72") * 32 * eps * (1 + B * (H + 3 * C)) / 3 < outer**2
    assert frac(seed) == F(3267, 117649)
    # Derivative bounds in weighted norms and at the common central point.
    gm = frac(m)
    assert root(720) * R * (1 + 2 * B) * root(1 + V**2) / (1 - F(".6") * N * V) < 11
    assert gm * (1 - 2 * B) > F(".06") and gm * (1 + 2 * B) < F(".4")
    bounds = (root(6 * N**2 + F(121, 60)), root(24 * N**2 + F(121, 6)), 11)
    for j, (a, target) in enumerate(zip(bounds, (1, 2, 5)), 1):
        assert 3 * gm * B * a / low(F(".75") ** j) < target
    assert 3 * F(1, 9) < F(".5")
    assert B * F("1.19") < F(".5")
    assert B * (1 + 4 * frac(q) * root(H**2 + N**2)) < 1
    assert 2 * B * (1 + 2 * frac(q)) < 2
    inv = F(1, 1) / F(".06")
    gp = F(".4")
    half = F(1, 2)
    p = 1 + half * 2 + half * inv + 2 * gp * (1 + gp)
    dp = 2 + 4 + half * 5 + inv + 2 * half * 2 * inv + half * inv**2 + 2 * (1 + 2 * gp)
    cap = (
        gp
        * (
            2 * inv * p * p
            + p * dp
            + half * (inv**2 * p * p + inv * p * dp + dp**2)
            + (4 + 6 * gp) * p * p
        )
        + p**3
    )
    assert cap < 10**5
    assert (10**5 / frac(seed) + 1) / B**2 < 10**8
    assert 2 * F(".19") / (1 - F(".19")) < F(".5")
    print(
        "PASS order-zero radial capture, analytic majorants and weighted norm margins",
        flush=True,
    )


def verify():
    norms = [{}, {}]
    for f, k, row in jets(order):
        if k == 2:
            # Compare all three coefficients to BRANCH_TOPOLOGY (11).
            for t in (-1, 0, 1):
                u = frac(m * b) * (t - F(3, 2))
                w = 15 * B
                independent = -F(3, 48941984) * (
                    11160240 * u**2 + 393120 * u * w + 8221 * w**2
                )
                assert (
                    frac(seed) * B**2 * sum(x * t**i for i, x in enumerate(row))
                    == independent
                )
            zz, sz, ss = -7 * row[0], -row[1], -3 * row[2]
            # -Phi_2 has diagonal ss,zz and off diagonal sqrt(21)*sz/2.
            for endpoint in (F("3.2"), 18):
                assert (ss - endpoint) * (zz - endpoint) > 21 * sz**2 / 4
            assert F("3.2") < ss < 18 and F("3.2") < zz < 18 and sz < 0
        if k == 1:
            assert (
                row[0] == 0
                and row[1] == -2 * frac(q) / 3
                and abs(row[1]) * low(3) > F(".74")
            )
        norms[f][k] = sum(
            abs(a) * root(3) ** i * root(7) ** (k - i) for i, a in enumerate(row)
        )
    assert set(norms[0]) == set(range(2, order + 1, 2))
    assert set(norms[1]) == set(range(1, order, 2))
    major = (10**8 + 1, 1)
    e = F(".001")
    assert inner + e < R
    for j, row in enumerate(norms):
        assert sum(v * R**k for k, v in row.items()) < (1 if j == 0 else F(".5"))
        drift = 2 * major[j] * ((inner + e) / R) ** (order + 1) / e**2
        drift += sum(
            k * (k - 1) * v * inner ** (k - 2) for k, v in row.items() if k >= 3
        )
        assert drift < F(".1")
    # Divide by radius squared. Every error term is increasing.
    extra = sum(v * outer ** (k - 2) for k, v in norms[0].items() if k >= 4)
    extra += major[0] * (outer / R) ** (order + 1) / outer**2
    assert extra < F(".2") and 3 * inner**2 > eps
    assert F(".74") - F(".1") * inner > F(".73")
    assert 6 / (37 * inner) > F(".1") / F(".73")
    print(
        "PASS exact degree-46 jets on 47 rays, both axes and independent quadratic form"
    )
    print(
        "PASS annulus .02 through .096, curvature, slope gradient and normal rotation"
    )
    print("PASS angular and slope counts from K =", frac(seed) * (1 - F(1, 18000)))


if __name__ == "__main__":
    analytic()
    verify()
