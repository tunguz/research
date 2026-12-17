"""Exact bivariate jets for ODD_EXTEND.md. Requires python-flint."""

from argparse import ArgumentParser
from flint import arb, ctx
from math import isqrt
from fractions import Fraction
from odd_maximum import (
    Q,
    P,
    X,
    ONE,
    ZERO,
    A,
    mean,
    solve_polynomial,
    cross,
    exp_remainder,
    coefficients as axial,
)

if not __debug__:
    raise RuntimeError("Enable assertions.")


def phase_gradient(p):
    # A L' - 3 X L = p - weighted_mean(p), all degrees allowed.
    vals = [Q(0)] * (p.degree() + 2)
    for i in range(p.degree(), 0, -1):
        vals[i - 1] = ((i + 1) * vals[i + 1] - p[i]) / (i + 2)
    t = P(vals)
    c = p[0] - t[1]
    assert A * t.derivative() - 3 * X * t == p - c
    return t, c


def line(n, degree, tilt, *, ratio=False, with_mean=False):
    # Formal series on a line. Confinement and curvature are separate tests.
    assert n >= 0 and degree >= 2 and not (ratio and with_mean)
    l = n + 3
    lam = l * (l + 1)
    energy = Q(3 * lam - 8, 3)
    b = Q(10, 3 * lam - 8)
    m = (1 - b) / 3
    alpha = 2 * (1 - m)
    beta = 2 * (1 - 2 * m)
    linear = 3 - 4 * m / alpha - 4 * m / beta
    Pl = P.legendre_p(l)
    J = Pl.derivative().derivative().derivative()
    F, U, v, j, Ef, Ev, Ej, B, N, grad, a, V, R = [[ZERO] for _ in range(13)]
    t = [ONE]
    if with_mean:
        x, density = [X], [ZERO]
    W = [J]
    k, delta, tau = [[Q(0)] for _ in range(3)]
    inv = [Q(1)]
    for r in range(1, degree + 1):
        rf, rv, rj = [exp_remainder(r, y, z) for y, z in ((F, Ef), (v, Ev), (j, Ej))]
        B.append(6 * m * rf + alpha * rv + beta * rj)
        N.append(2 * m * rf + alpha * rv)
        R.append(3 * rf + 2 * rv + rj)
        # Solve for the part orthogonal to degrees zero and one.
        source = 2 * cross(r, inv, U) - B[r] - cross(r, inv, B)
        source += A * sum((grad[i] * U[r - i].derivative() for i in range(1, r)), ZERO)
        uhigh, odd = solve_polynomial(-source, 1, 2, ONE, X)
        assert odd == 0
        uhigh -= mean(uhigh)
        src = (
            alpha / b * (uhigh + cross(r, inv, U))
            + N[r]
            + cross(r, inv, N)
            - lam * cross(r, inv, F)
        )
        src -= A * sum((grad[i] * F[r - i].derivative() for i in range(1, r)), ZERO)
        # Prescribing F_1 (degree one in X) fixes U's degree-one output.
        slope = Q(tilt) if r == 1 else Q(0)
        uslope = b / alpha * ((lam - 2) * slope - 3 * mean(src * X))
        uhigh += uslope * X
        src += alpha / b * uslope * X
        src0 = mean(src)
        fh, missing = solve_polynomial(src - src0, l, 2, ONE, Pl)
        assert missing == 0, ("resonant flux", r)
        assert 3 * mean(fh * X) == slope
        if r == 1:
            fh += Pl
        part = (1 - b) * (fh + b * rf) + cross(r, delta, a)
        square = A * cross(r, grad, grad)
        g, c = phase_gradient(part - square)
        grad.append(g)
        a.append(part - c)
        V.append(35 * (-a[r] / 6 - X * g / 2 + square / 4))
        rhs = V[r] * J + cross(r, V, W) - cross(r, tau, W)
        sol, shift = solve_polynomial(rhs, n, 8, A**3, J)
        W.append(sol)
        tau.append(shift)
        delta.append((shift - sum(tau[i] * delta[r - i] for i in range(1, r))) / energy)
        inv.append(delta[r] + sum(delta[i] * inv[r - i] for i in range(1, r)))
        c0 = (delta[r] - c) / (1 - b)
        F.append(fh + c0)
        U.append(uhigh + b / alpha * (lam * c0 - src0))
        slope = (g + cross(r, grad, t)).integral()
        t.append(slope - mean(slope))
        Ef.append(F[r] + b * rf)
        k.append(
            linear * mean(Ef[r] + cross(r, t, Ef)) - b * mean(R[r] + cross(r, t, R))
        )
        v.append(U[r] - 3 * F[r])
        j.append(3 * F[r] - 2 * U[r] + k[r])
        Ev.append(v[r] + b * rv)
        Ej.append(j[r] + b * rj)
        # Constant projection of the remaining flux with the k term included.
        assert (
            mean(
                source
                + 2 * U[r]
                - beta / b * (k[r] + sum(inv[i] * k[r - i] for i in range(1, r)))
            )
            == 0
        )
        if with_mean:
            # The zeroth and first volume moments of E=(exp(bF)-1)/b.
            primitive = t[r].integral()
            x.append(primitive - primitive(-1))
            density.append(Ef[r] + cross(r, t, Ef))
            yield k[r] / b, mean(density[r]), mean(X * density[r] + cross(r, x, density))
        else:
            # log(k_R/k_L) = integral of t_X/t on [-1,1].
            yield 2 * mean(g) if ratio else k[r] / b


def frac(q):
    return Fraction(int(q.numerator), int(q.denominator))


def pencil(l, degree, *, ratio=False):
    """Recover terms of each homogeneous polynomial on the (tilt, Legendre) lines."""
    even = l % 2 == 0 and not ratio
    points = list(range(1 + degree // 2) if even else range(degree + 1))
    values = {x: list(line(l - 3, degree, x, ratio=ratio)) for x in points}
    if even:
        assert values[0] == list(axial(l - 3, degree))
    rows = []
    for k in range(1, degree + 1):
        vals = [values[x][k - 1] for x in points]
        arg = [x * x if even else x for x in points]
        out = ZERO
        basis = ONE
        for x, y in zip(arg, vals):
            out += (y - out(x)) / basis(x) * basis
            basis *= X - x
        if even:
            out = P(
                [
                    out[i // 2] if i % 2 == 0 else Q(0)
                    for i in range(2 * out.degree() + 1)
                ]
            )
        assert all(out(x) == y for x, y in zip(points, vals))
        assert out.degree() <= k
        rows.append([frac(out[i]) for i in range(k + 1)])
    return rows


def hessian(l, rad, R=Fraction(".019"), K=100):
    q = rad / R
    for d in range(2, 26):
        # Sum 6*K*j^2*q^(j-2) for j>d
        tail = (
            6
            * K
            * q ** (d - 1)
            * (
                (d + 1) ** 2 / (1 - q)
                + 2 * (d + 1) * q / (1 - q) ** 2
                + q * (1 + q) / (1 - q) ** 3
            )
        )
        if tail < 1:
            break
    assert tail < 1
    data = pencil(l, d)
    assert data[0][1] == 0
    assert data[0][0] > 0 if l % 2 == 0 else data[0][0] == 0
    til, leg = upper_sqrt(3), upper_sqrt(2 * l + 1)
    qs, qt = 2 * data[1][0] * (2 * l + 1), 6 * data[1][2]
    cross0 = abs(data[1][1]) * til * leg
    drift = tail
    for k, co in enumerate(data[2:], start=3):
        mag = sum(abs(c) * til**i * leg ** (k - i) for i, c in enumerate(co))
        drift += k * (k - 1) * mag * rad ** (k - 2)
    if l == 10:
        assert R == Fraction(".034") and K == 115 and rad == Fraction(".018")
        assert data[0][0] * leg < Fraction(".094")
        assert cross0 == 0 and -qs - drift > 31 and -qt - drift > 8
        assert (
            Fraction(".094") ** 2 / 46 + Fraction(1, 10**9) < 4 * Fraction(".007") ** 2
        )
    if l == 12:
        assert R == Fraction(".030") and K == 115 and rad == Fraction(".014")
        assert data[0][0] * leg < Fraction(".061")
        assert cross0 == 0 and -qs - drift > 31 and -qt - drift > 8
        assert (
            Fraction(".061") ** 2 / 46 + Fraction(1, 10**9) < 4 * Fraction(".0049") ** 2
        )
    if l == 14:
        assert R == Fraction(".023") and rad == Fraction(".0108")
        assert data[0][0] * leg < Fraction(".0432")
        assert cross0 == 0 and -qs - drift > 31 and -qt - drift > 8
        assert (
            Fraction(".0432") ** 2 / 46 + Fraction(1, 10**9)
            < 4 * Fraction(".0032") ** 2
        )
    return (
        d,
        min(-qs, -qt) - cross0 - drift,
        max(abs(qs), abs(qt)) + cross0 + drift,
        drift,
    )


def upper_sqrt(x):
    return Fraction(1 + isqrt(x * 10**20), 10**10)


def radius(l):
    if l == 10:
        return Fraction(".018")
    if l == 12:
        return Fraction(".014")
    if l == 14:
        return Fraction(".0108")
    if not 16 <= l < 200:
        raise ValueError("Only degrees 10, 12, 14 and 16 through 199")
    return Fraction(
        {16: 5400, 18: 3400, 20: 2400, 22: 1800, 24: 1400, 26: 1100, 28: 900}.get(
            l, 750
        ),
        10**6,
    )


def check_hessian(l):
    R = Fraction({10: ".034", 12: ".030", 14: ".023"}.get(l, ".019"))
    d, lower, upper, err = hessian(l, radius(l), R, 115 if l in (10, 12) else 100)
    assert lower > 8 and upper < 35, (l, d, float(lower), float(upper))
    return d, lower, upper, err


def enclose(n, degree):
    """Rational lower and upper bounds for log(M_n/K_n) on the extended orders."""
    if n < 1 or n >= 197 or n % 2 == 0 or degree < 2:
        raise ValueError("Use an odd order from 1 through 195 and degree at least two.")
    if n == 1:
        from one_enclosure import log_gain

        return log_gain(degree)
    l = n + 3
    coeff = P([Q(0), *axial(n, degree)])
    assert coeff[1] > 0 and coeff[2] < 0
    b = Q(10, 3 * l * (l + 1) - 8)
    root = Q(isqrt((2 * l + 1) * 10**20), 10**10)
    R = Q({6: 56, 8: 45, 10: 34, 12: 30, 14: 23}.get(l, 19), 1000)
    K = {6: 120, 8: 120, 10: 115, 12: 115}.get(l, 100)
    # The two lowest Hessians are checked in three_path.py and five_path.py.
    inner = Fraction(".022") if l == 6 else Fraction(".012") if l == 8 else radius(l)
    hi = root * Q(inner.numerator, inner.denominator)
    lo = Q(0)
    derivative = coeff.derivative()
    for _ in range(30 + 12 * degree):
        t = (lo + hi) / 2
        if derivative(t) > 0:
            lo = t
        else:
            hi = t
    y = (lo + hi) / 2
    q = y / (root * R)
    assert 0 < q < 1
    value = coeff(y)
    e0 = K * R**2 * q ** (degree + 1) / (1 - q)
    e1 = K * R / root * q**degree * (degree + 1 - degree * q) / (1 - q) ** 2
    correction = Q(2 * l + 1, 14 if l == 6 else 16) * (abs(derivative(y)) + e1) ** 2
    return b * b * (value - e0), b * b * (value + e0 + correction)


def show(n, degree):
    l = n + 3
    lo, hi = enclose(n, degree)
    b = Q(10, 3 * l * (l + 1) - 8)
    m = (1 - b) / 3
    seed = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    ctx.prec = 160 + degree * 20 + 12 * l.bit_length()
    gain = arb(lo).union(arb(hi))
    print("order", n, "degree", degree)
    print("(n+3)^9 log(M_n/K_n)", (gain * l**9).str(18))
    print("M_n", (seed * gain.exp()).str(36), flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("orders", nargs="*", type=int, default=[15, 17, 195])
    cli.add_argument("--degree", type=int, default=7)
    args = cli.parse_args()
    for n in args.orders:
        show(n, args.degree)
