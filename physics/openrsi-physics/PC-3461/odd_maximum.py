"""Upper angular maximum for odd n >= 1. See FINITE_PROGRESS.md.

All spectral polynomials and Taylor coefficients use exact rationals.
Only the final transcendental evaluation uses Arb balls.
"""

from flint import fmpq as Q, fmpq_poly as P, arb, ctx
from math import comb, isqrt
from argparse import ArgumentParser

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


X = P([0, 1])
A = 1 - X**2
ONE = P([1])
ZERO = P([])


def mean(p):
    primitive = p.integral()
    return (primitive(1) - primitive(-1)) / 2


def solve_polynomial(p, k, mode, weight, eigenfunction):
    """Invert k(k+mode-1)+A*D^2-mode*X*D on the orthogonal complement."""
    vals = [Q(0)] * (p.degree() + 3)
    e = k * (k + mode - 1)
    shift = Q(0)
    # Padded so the derivative at the top degree is also defined.
    for i in range(p.degree(), -1, -1):
        rhs = p[i] - shift * eigenfunction[i] - (i + 2) * (i + 1) * vals[i + 2]
        if i == k:
            shift = rhs / eigenfunction[i]
        else:
            vals[i] = rhs / (e - i * (i + mode - 1))
    t = P(vals)
    val = t - eigenfunction * (
        mean(weight * eigenfunction * t) / mean(weight * eigenfunction**2)
    )
    assert (
        e * val + A * val.derivative().derivative() - mode * X * val.derivative()
        == p - shift * eigenfunction
    )
    return val, shift


def phase_gradient(p):
    # A L' - 3 X L = p - weighted_mean(p), p even and L odd.
    assert all(p[i] == 0 for i in range(1, p.degree() + 1, 2))
    vals = [Q(0)] * (p.degree() + 2)
    for i in range(p.degree(), 0, -2):
        vals[i - 1] = ((i + 1) * vals[i + 1] - p[i]) / (i + 2)
    t = P(vals)
    c = p[0] - t[1]
    assert A * t.derivative() - 3 * X * t == p - c
    return t, c


def exp_remainder(r, arg, scaled):
    # Coefficient r of (exp(b*arg)-1-b*arg)/b^2. scaled=(exp(b*arg)-1)/b.
    return sum((i * arg[i] * scaled[r - i] for i in range(1, r)), ZERO) / r


def cross(r, x, y):
    return sum((x[i] * y[r - i] for i in range(1, r)), ZERO)


def coefficients(n, degree):
    assert n >= 1 and n % 2 and degree >= 2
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
    W = [J]
    k, delta, tau = [[Q(0)] for _ in range(3)]
    inv = [Q(1)]
    for r in range(1, degree + 1):
        rf, rv, rj = [exp_remainder(r, y, z) for y, z in ((F, Ef), (v, Ev), (j, Ej))]
        B.append(6 * m * rf + alpha * rv + beta * rj)
        N.append(2 * m * rf + alpha * rv)
        R.append(3 * rf + 2 * rv + rj)
        # Only even Legendre degrees occur. The constant in B is immaterial.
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
        src0 = mean(src)
        fh, missing = solve_polynomial(src - src0, l, 2, ONE, Pl)
        assert missing == 0, ("resonant flux", r)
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
        yield k[r] / b


def enclose(n, degree):
    """Return an exact rational enclosure of log(M_n/K_n)."""
    if n < 1 or n % 2 == 0 or degree < 2:
        raise ValueError("Use odd n >= 1 and Taylor degree >= 2.")
    if n < 197:
        from odd_extend_jets import enclose as finite_enclosure

        return finite_enclosure(n, degree)
    l = n + 3
    b = Q(10, 3 * l * (l + 1) - 8)
    coeff = [0, *coefficients(n, degree)]
    lam = l * (l + 1)
    gaunt = Q((2 * l + 1) * comb(l, l // 2) ** 3, (3 * l + 1) * comb(3 * l, 3 * l // 2))
    linear = Q(25 * lam, (lam - 1) * (lam + 4))
    assert coeff[1] == linear / b * gaunt * Q(13 * lam - 8, (lam - 2) * (3 * lam - 8))
    assert coeff[1] > 0 and coeff[2] < 0
    polynomial = P(coeff)
    derivative = polynomial.derivative()
    root_lo = Q(isqrt((2 * l + 1) * 10**20), 10**10)
    assert root_lo**2 <= 2 * l + 1
    lo = Q(0)
    hi = Q(29, 10**6) * root_lo
    assert hi**2 > Q(256 * (2 * l + 1), l**5)
    for _ in range(30 + 12 * degree):
        mid = (lo + hi) / 2
        if derivative(mid) > 0:
            lo = mid
        else:
            hi = mid
    y = (lo + hi) / 2
    rad = Q(1, 200)
    rho = rad * root_lo
    q = y / rho
    assert 0 < q < 1
    value = polynomial(y)
    valerr = 70 * rad**2 * q ** (degree + 1) / (1 - q)
    deriverr = 70 * rad**2 / rho * q**degree * (degree + 1 - degree * q) / (1 - q) ** 2
    correction = (2 * l + 1) * (abs(derivative(y)) + deriverr) ** 2 / Q(19, 10)
    return b * b * (value - valerr), b * b * (value + valerr + correction)


def show(n, degree):
    l = n + 3
    lo, hi = enclose(n, degree)
    b = Q(10, 3 * l * (l + 1) - 8)
    m = (1 - b) / 3
    seed = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    ctx.prec = 160 + 20 * degree + 12 * l.bit_length()
    gain = arb(lo).union(arb(hi))
    peak = arb(seed) * gain.exp()
    digits = 30 + 4 * degree
    print("order", n, "degree", degree, flush=True)
    print("log(M_n/K_n)", gain.str(digits))
    print("(n+3)^9 log(M_n/K_n)", (gain * l**9).str(digits))
    print("M_n", peak.str(digits), flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("orders", nargs="*", type=int, default=[197])
    cli.add_argument("--degree", type=int, default=7)
    args = cli.parse_args()
    for order in args.orders:
        show(order, args.degree)
