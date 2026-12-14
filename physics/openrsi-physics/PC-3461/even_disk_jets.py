"""Order-four and order-six Taylor and curvature checks in warp coefficients."""

from fractions import Fraction as D

from odd_extend_jets import frac
from odd_extend_bounds import root, low
from odd_maximum import A, X, P, Q, mean, solve_polynomial, ZERO, ONE


def rfrom(e, q):
    y = e.integral().integral() * 2 * q
    return y - (y(1) + y(-1)) / 2 - X * (y(1) - y(-1)) / 2


def line(order, tilt, d):
    j = order + 3
    c = j * (j + 1) - 6
    b = Q(10, 3 * c + 10)
    q = 1 - b
    m = q / 3
    assert 10 * m == b * c and q * (c - 6) + 28 * m == c
    seed = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    pj = P.legendre_p(j)
    p0 = pj.derivative().derivative().derivative()
    E = [ZERO]
    W = [p0]
    D = [ZERO]
    for n in range(1, d + 1):
        dd = W[n - 1] + sum((b * E[i] * W[n - 1 - i] for i in range(1, n)), ZERO)
        v = dd.integral().integral().integral()
        c0 = -Q(1, c) * (
            W[n - 1][1]
            + sum(
                D[i][0] * W[n - 1 - i][1] + 3 * D[i][1] * W[n - 1 - i][0]
                for i in range(1, n)
            )
        )
        v += X * X * c0 / 2
        v = v - mean(v) + X * ((tilt if n == 1 else 0) - 3 * mean(v * X))
        E.append(v)
        D.append(rfrom(v, q))
        src = sum(
            (
                D[i] * W[n - i].derivative().derivative()
                + 4 * D[i].derivative() * W[n - i].derivative()
                + 28 * m * E[i] * W[n - i]
                for i in range(1, n + 1)
            ),
            ZERO,
        )
        w, t = solve_polynomial(-src, order, 8, A**3, p0)
        E[n] += t / c
        D[n] -= q * A * t / c
        corr = sum((E[i] * W[n - i] for i in range(1, n + 1)), ZERO)
        w -= b * p0 * mean(A**3 * p0 * corr) / mean(A**3 * p0**2)
        W.append(w)
        # Test the undivided jet identity at all x, including its constant.
        transport = A * W[n - 1].derivative() + 3 * A.derivative() * W[n - 1]
        for i in range(1, n):
            transport += (
                D[i] * W[n - 1 - i].derivative() + 3 * D[i].derivative() * W[n - 1 - i]
            )
        assert transport + c * E[n].derivative().derivative() == ZERO
        assert E[n].derivative().derivative().derivative() == dd
        assert mean(A**3 * p0 * (w + b * corr)) == 0
        assert mean(E[n] * pj) == (Q(1, 2 * j + 1) if n == 1 else 0)
    g = P([m] + [m * b * h(-1) for h in E[1:]])
    u = P([m * b * h.derivative()(-1) for h in E])
    a = P([2 * b] + [b * h.derivative()(-1) for h in D[1:]])
    ap = P([2 * b] + [-b * h.derivative()(1) for h in D[1:]])
    e = P([Q(0)] + [b * h(-1) for h in W[:d]])
    p = a * u + 2 * g * (1 - g)
    K = 2 * g * p * (-3 * a**3 * e / 10 + 2 * (1 - g) * (p - g))
    # Reconstruct the same conserved value in the opposite orientation.
    gr = P([m] + [m * b * h(1) for h in E[1:]])
    ur = P([-m * b * h.derivative()(1) for h in E])
    er = P([Q(0)] + [-b * h(1) for h in W[:d]])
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

    return K, log(ap) - log(a), P([mean(e) for e in E])


def jets(order, d):
    vals = [line(order, i, d) for i in range(d + 1)]
    for f in (0, 1, 2):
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


DEGREE = 28
# Complex radius, upper bound for |h|, first and final real radii, relative
# angular width divided by b². The enclosing chart and radius deductions
# are checked separately in even_disk.py.
cases = {
    4: (".074", ".08", ".0565", ".022", ".001"),
    6: (".060", ".06", ".0494", ".014", ".0004"),
}


def verify(order):
    R, H, outer, r, eps = map(D, cases[order])
    j = order + 3
    size = 2 * j + 1
    b = D(10, 3 * j * (j + 1) - 8)
    q = 1 - b
    norms = [{}, {}, {}]
    for f, i, row in jets(order, DEGREE):
        if i == 1:
            assert f == 1 and row[0] == 0 and row[1] == -2 * q / 3
            assert low(3) * abs(row[1]) > 1
        if i == 2:
            # Off-diagonal is sqrt(3*size)*sz/2 in the symmetric matrix.
            zz, sz, ss = size * row[0], row[1], 3 * row[2]
            if f == 0:
                assert -17 < ss < -4 and -17 < zz < -4
                for val in (4, 17):
                    assert (ss + val) * (zz + val) > 3 * size * sz**2 / 4
            else:
                assert f == 2 and ss < -D(".1") and zz < -D(".1")
                assert (ss + D(".1")) * (zz + D(".1")) > 3 * size * sz**2 / 4
                print(
                    "Order", order, "mean h2 on the unnormalized ray:", row, flush=True
                )
        norms[f][i] = sum(
            abs(x) * root(3**k * size ** (i - k)) for k, x in enumerate(row)
        )

    for f, row in enumerate(norms):
        assert set(row) == set(range(1 if f == 1 else 2, DEGREE + 1, 2))
        assert sum(x * R**i for i, x in row.items()) < (1, 1, D(".002"))[f]
    print(
        "PASS both axes on 29 exact rays, quadratic forms, slope gradient, sums at R",
        R,
        flush=True,
    )
    # Reflection makes Phi and the mean even, the log slope J odd.
    # Thus the remainders vanish through degree 29 for Phi and h.
    major = (10**8 + 1, 2, H + D(".002"))
    powers = (30, 29, 30)
    assert DEGREE == 28 and 0 < r < outer < R

    def error(f, t):
        a = sum(x * t ** (i - 2) for i, x in norms[f].items() if i >= 3)
        return a + major[f] * (t / R) ** powers[f] / t**2

    assert error(2, outer) < D(".08")
    assert error(0, r) < D(".1") and D("3.9") * r**2 > eps
    e = D(".001")
    assert r + e < R
    for f in (0, 1):
        drift = sum(
            i * (i - 1) * x * r ** (i - 2) for i, x in norms[f].items() if i >= 3
        )
        drift += 2 * major[f] * ((r + e) / R) ** powers[f] / e**2
        assert drift < D(".4")
    assert 1 - D(".4") * r > D(".99")
    assert 7 / (35 * r) > D(".4") / D(".99")
    print(
        "PASS h <= -.02 rho² through",
        outer,
        "and strict angular exclusion at",
        r,
        flush=True,
    )
    print(
        "PASS Hessian variations < .4, gradient > .99 and winding bounds through",
        r,
        flush=True,
    )


if __name__ == "__main__":
    for n in cases:
        verify(n)
