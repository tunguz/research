"""Exact checks and finite-cut error bounds for bend_tail.md. Python 3.9+."""

from fractions import Fraction as Q
from typing import NamedTuple


class Budget(NamedTuple):
    I_tail: Q
    B_tail: Q
    M_minus_one: Q
    M_dot: Q
    ell: Q
    ell_dot: Q
    n: Q
    n_dot: Q


def budget(T, a_lower, omega_lower, h0, j0, radial0, theta1, k1):
    """Upper bounds once (1) holds, with nonnegative rational inputs as in §4.

    T is the actual positive cut in the integral coordinate. a_lower and
    omega_lower may be replaced by 1/160 and 19/10. All other inputs bound
    absolute values or norms from above. Dots denote derivatives in log time.
    """
    T, a, w, h0, j0, radial0, theta1, k1 = map(
        Q, (T, a_lower, omega_lower, h0, j0, radial0, theta1, k1)
    )
    if min(T, a, w) <= 0 or min(h0, j0, radial0, theta1, k1) < 0:
        raise ValueError("Invalid input bound")
    A = min(Q(1, 10**5), 2 * h0)
    N = 20 * A
    J = 2 * (j0 + 130 * A * radial0 + 210 * A * theta1)
    R = radial0 + 110 * J + 800 * A * theta1
    Z = 2 * theta1 + 9 * A * J
    H = theta1 + J / w
    B = (
        5 * J**2
        + 9 * N * J * (R + Q("2.1") * theta1)
        + 21 * N / a * (Q(".75") * A + 3 / w) * (Z + 3 * H) ** 2
        + 22 * A * N / a * k1 * Z
    ) / T
    c = N / (a * T**2)
    return Budget(
        11 * A * N / (a * T),
        B,
        260 * N,
        65 * N,
        Q(".75") * A * c,
        2 * A * c,
        c / w,
        Q("1.04") * c,
    )


def terminal_error(bounds, T, a_upper, r0, v0, phase):
    """The error in §5 using upper bounds on |r(0)|, |v(0)| and |V| componentwise."""
    T, a, r0, v0 = map(Q, (T, a_upper, r0, v0))
    N, Np, Z, Zp, H, flux = map(Q, phase)
    if min(T, a) <= 0 or min(r0, v0, N, Np, Z, Zp, H, flux) < 0:
        raise ValueError("Invalid input bound")
    B = bounds
    sigma = a * T * (1 + r0) * B.n_dot + (1 + B.M_minus_one) * v0 / T
    return (
        B.M_minus_one * Zp
        + B.M_dot * Z / T
        + B.ell * Np
        + B.ell_dot * N / T
        + 6 * B.n * flux
        + 6 * sigma * H
    )


def curvature_upper(bounds, T, a_upper, r0, v0, vb, test, zprime_lower, k2, ktest):
    """Bound (12) or None if the normal lower bound fails.

    vb and test hold upper bounds for the absolute components of V_b and
    V_zeta(T). zprime_lower is a lower bound for |(V_zeta(T))_{Z'}|.
    k2 and ktest bound |K_xixi| and |K_zeta| from above.
    """
    zprime_lower, k2, ktest = map(Q, (zprime_lower, k2, ktest))
    if min(zprime_lower, k2, ktest) < 0 or zprime_lower > Q(test[3]):
        raise ValueError("Invalid input bound")
    err_b = terminal_error(bounds, T, a_upper, r0, v0, vb)
    err_n = terminal_error(bounds, T, a_upper, r0, v0, test)
    d = zprime_lower - err_n - bounds.I_tail * ktest
    if d <= 0:
        return None
    return (Q(vb[3]) + err_b + bounds.I_tail * k2 + bounds.B_tail) / d


def signed_margin(bounds, T, a_upper, r0, v0, center, error=None):
    """Lower bound for (13) with phase and angular data in a single box.

    Order is N, N', Z, Z', H, J_f, K variation. Use validated cut inputs
    and any comparison vector with eta dot zeta <= 1. The caller forms
    the combined vector and verifies this directional constraint.
    """
    c = tuple(map(Q, center))
    d = (Q(0),) * 7 if error is None else tuple(map(Q, error))
    if len(c) != 7 or len(d) != 7 or min(d) < 0:
        raise ValueError("Expected seven coordinates and nonnegative radii")
    upper = [abs(x) + y for x, y in zip(c, d)]
    if not 0 <= bounds.M_minus_one < 1:
        raise ValueError("Need the positive M bound of (8)")
    # z - eps*abs(z) increases. The minimum is at the lower endpoint.
    upper[3] = abs(c[3] - d[3])
    err = terminal_error(bounds, T, a_upper, r0, v0, upper[:6])
    return c[3] - d[3] - err - bounds.I_tail * upper[6] - bounds.B_tail


def _norm_bounds(intervals, bits):
    from math import isqrt

    if not isinstance(bits, int) or bits < 1:
        raise ValueError("Expected positive precision")
    scale = 1 << bits
    low = sum(max(Q(0), l, -h) ** 2 for l, h in intervals)
    high = sum(max(abs(l), abs(h)) ** 2 for l, h in intervals)
    a = isqrt((low * scale**2).__floor__())
    b = isqrt((high * scale**2).__floor__())
    return Q(a, scale), Q(b + int(b * b < high * scale**2), scale)


def _ratio(box, norms):
    l, h = box
    a, b = norms
    if not 0 < a <= b or l > h:
        raise ValueError("Invalid ratio enclosure")
    return l / (a if l < 0 else b), h / (a if h > 0 else b)


def signed_enclosure(bounds, T, a_upper, r0, v0, linear, quadratic=None, bits=96):
    """Signed curvature interval, unit normal box and normal norm interval.

    The three linear pairs are boxes (center, radii) for (V_i, K_i).
    The optional quadratic pair encloses (V_b, K_xixi) for a true unit
    tangent. Use a budget for this tangent if supplying the pair.
    Returns None instead of an interval or normal when not resolved.
    """
    args = (bounds._replace(B_tail=Q(0)), T, a_upper, r0, v0)

    def interval(box):
        c, d = box
        c = tuple(map(Q, c))
        d = tuple(map(Q, d))
        return signed_margin(*args, c, d), -signed_margin(*args, [-x for x in c], d)

    axes = tuple(interval(box) for box in linear)
    if len(axes) != 3:
        raise ValueError("Expected three linear boxes")
    norms = _norm_bounds(axes, bits)
    if norms[0] <= 0:
        return None, None, norms
    normal = tuple(_ratio(x, norms) for x in axes)
    if quadratic is None:
        return None, normal, norms
    lo, hi = interval(quadratic)
    return _ratio((-hi - bounds.B_tail, -lo + bounds.B_tail), norms), normal, norms


def _intersection(rows):
    """Solve m affine equations in m variables. Skip singular intersections."""
    a = list(map(list, rows))
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return None
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(len(a)):
            if i != j and a[j][i]:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return tuple(-row[-1] for row in a)


def optimized_margin(bounds, T, a_upper, r0, v0, base, nulls=()):
    """Best signed_margin over real coefficients for independently boxed nulls.

    base and each given null are (center, radius) pairs. Every null must
    have zero true terminal pairing. Return a certified lower bound and
    rational coefficients. Intended for at most four nulls.
    """
    from itertools import combinations, product

    pairs = [(tuple(map(Q, c)), tuple(map(Q, d))) for c, d in (base, *nulls)]
    if any(len(c) != 7 or len(d) != 7 or min(d) < 0 for c, d in pairs):
        raise ValueError("Invalid box")
    m = len(pairs) - 1
    rows = [tuple(c[i] for c, d in pairs[1:]) + (pairs[0][0][i],) for i in range(7)]
    rows += [tuple(Q(i == j) for j in range(m)) + (Q(0),) for i in range(m)]
    # Within any orthant the lower Z' endpoint is affine. Its zero
    # set contributes at most one row to any vertex in that orthant.
    z = rows.pop(3)
    offsets = [tuple(set((d[3], -d[3]))) for _, d in pairs[1:]]

    def choices():
        yield from combinations(rows, m)
        if m:
            for shift in product(*offsets):
                edge = tuple(x + y for x, y in zip(z, shift)) + (
                    z[-1] - pairs[0][1][3],
                )
                for other in combinations(rows, m - 1):
                    yield other + (edge,)

    best = None
    for choice in choices():
        a = _intersection(choice)
        if a is None:
            continue
        c, d = map(list, pairs[0])
        for t, (x, y) in zip(a, pairs[1:]):
            c = [ci + t * xi for ci, xi in zip(c, x)]
            d = [di + abs(t) * yi for di, yi in zip(d, y)]
        margin = signed_margin(bounds, T, a_upper, r0, v0, c, d)
        if best is None or margin > best[0]:
            best = margin, a
    return best


def _check_margin():
    from itertools import product

    def axial(x, radius=0):
        return [0, 0, 0, x, 0, 0, 0], [0, 0, 0, radius, 0, 0, 0]

    args = (Budget(0, Q(1, 2), 0, 0, 0, 0, 0, 0), 1, 1, 0, 0)
    linear = [axial(1), axial(2), axial(2)]
    k, normal, norms = signed_enclosure(*args, linear, axial(6))
    assert (
        norms == (3, 3) and k == (-Q(13, 6), -Q(11, 6)) and normal[1] == (Q(2, 3),) * 2
    )
    linear = [axial(2, 1), axial(0), axial(0)]
    assert signed_enclosure(*args, linear, axial(-6))[0] == (Q(11, 6), Q(13, 2))
    assert signed_enclosure(*args, linear, axial(6))[0] == (-Q(13, 2), -Q(11, 6))
    assert signed_enclosure(*args, linear, axial(0))[0] == (-Q(1, 2), Q(1, 2))
    assert signed_enclosure(*args, [axial(0)] * 3, axial(1))[0] is None
    # Synthetic boxes with three nonzero weights, two null directions.
    b = Budget(Q(1, 2), Q(1, 10), 0, 0, 1, 1, 0, 0)
    args = (b, 1, 1, 0, 0)
    box = ([3, -2, 0, 12, 0, 0, 1], [0] * 7)
    nulls = [
        ([1, 1, 0, 0, 0, 0, 0], [0] * 7),
        ([1, -1, 0, 0, 0, 0, 0], [0, 0, 0, Q(1, 5), 0, 0, 0]),
    ]
    assert optimized_margin(*args, box) == (Q(32, 5), ())
    assert optimized_margin(*args, box, nulls) == (Q(109, 10), (-Q(1, 2), -Q(5, 2)))
    # Check the lower enclosure for nonzero errors against every corner.
    b = budget(10, "1/160", "1.9", "1e-6", "1e-3", "1e-2", 1, 2)
    args = (b, 10, 1, "1e-4", "1e-6")
    c = [-5, 3, 0, 1, -1, 2, -1]
    d = [Q(i, 10) for i in range(1, 8)]
    low = signed_margin(*args, c, d)
    assert low == min(
        signed_margin(*args, [x + s * y for x, y, s in zip(c, d, signs)])
        for signs in product((-1, 1), repeat=7)
    )


def check():
    _check_margin()
    # z omega squared and the elementary operator bounds.
    z0, z1 = Q(1, 160), Q(1, 2)
    assert Q(81, 1024) ** 2 > z0
    for z in (z0, z1):
        w2 = (40 - 35 * z) / (12 * z)
        assert Q("1.9") ** 2 < w2 < 24**2
        assert z**2 * w2 > Q(1, 49)
        assert z * w2 >= Q(15, 8)
        assert (w2 + Q(".25")) ** 2 < Q(25) ** 2 * w2
        assert (w2 + Q(".25")) / w2 <= Q(16, 15) < Q("1.04") ** 2
        assert (20 / (3 * z)) ** 2 < 50**2 * w2
    assert 1 + Q(".5") / Q("1.9") < Q("1.3")
    assert Q(8, 15) < Q(".54") and Q(".54") / Q("1.9") < Q(".29")

    # D/a, with polynomial-exponential coefficients from §1.
    C = [3, 4, Q(4, 3), Q(2, 3)]
    Ct = [4, 8, Q(8, 3), Q(4, 3)]
    U, E = [1, 1, 2, -1], [2, 3, 6, 0]
    mult = [160, 7, Q(".54"), Q(".29")]
    eps, rho, small, rmax = Q("1e-5"), Q("4e-12"), Q("1e-10"), Q(".001")
    vel, beta = Q("1.04"), Q(".25")
    assert 1 / (1 - 2 * small - 6 * eps / Q("1.9")) < Q("1.001")

    def D(i, j, theta=False, g=False):
        coeff = Ct if theta else C
        return (
            mult[j]
            * Q("1.001")
            * sum(
                c * abs(u) ** i * e**j * (Q(e, 6) if g else 1)
                for c, u, e in zip(coeff, U, E)
            )
        )

    # F and G. The x derivatives below use x=omega*e at fixed theta.
    assert D(2, 0) < 3000
    assert 8 * 7 + small * D(2, 1) + eps * D(1, 2) < 80
    assert Q(4, 3) * 160 + small * D(2, 0, g=True) + eps * D(1, 1, g=True) < 300
    assert small * D(1, 1, g=True) + eps * D(0, 2, g=True) < Q(".001")
    assert D(2, 0, theta=True) < 4000 and D(1, 1, theta=True) < 450
    assert D(1, 0, True, True) < 1800 and D(0, 2, True, True) < 80
    assert 3000 * small + 80 * eps < 1
    assert 6 - eps * D(0, 3) > Q("5.8")

    # Alternative entry test. The larger u range only needs F_u and F_x.
    extended = Q("1e-4")
    assert 1 / (1 - 2 * extended - 6 * eps / Q("1.9")) < Q("1.001")
    assert 8 * 7 + extended * D(2, 1) + eps * D(1, 2) < 80
    assert 2 - 3000 * extended - 80 * eps > Q("1.69")
    assert Q("6.4") + eps * D(0, 3) < Q("6.42")
    alt = (Q("3.21") + Q("3.001") * vel**2) * Q("1e-12")
    assert alt / Q("1.69") < rho and alt / Q("1.999") < 5 * rho

    # No exit, then weighted amplitude and derivative bounds.
    r = 1 - rmax
    assert Q(".0001") + 80 * eps + 3000 * rho < rmax
    assert Q(".0001") + rmax / 2 < rmax
    assert Q("1.3") * ((2 + rmax) * 6 + 3) * rho / Q("2.9") < Q("6e-6") ** 2
    assert 3 * r > Q("2.9")
    assert 3 * vel**2 / (beta * (1 + beta)) < Q("10.5")
    assert 3 * vel**2 / (2 * beta * (1 + 2 * beta)) < Q("4.4")
    common = 3 * rmax * vel + 25 * rmax + Q(".001")
    force = (common + 300 * Q("10.5") * eps) / r
    assert 4 * force < Q(".25")
    assert vel + 25 + force < 27
    assert 27 + vel < 29
    assert Q("6e-6") / Q(".75") < eps

    # Tangent.
    assert 6 * vel**2 / (2 * beta * (1 + 2 * beta)) < 9
    assert 450 + 4000 * Q("4.4") * eps < 500
    assert (1800 * Q("4.4") + 40) * eps + 50 < 51
    assert (80 + 3000 * 9 * eps) / (1 - beta) < 110
    assert 500 / (1 - beta) < 800
    assert 27 + 2 * vel < 30
    assert 4 * (common + 300 * 9 * eps + 30 * 110 * eps) / r < Q(".5")
    assert 4 * 30 / r < 130 and 4 * (51 + 30 * 800 * eps) / r < 210

    # Adjoint.
    assert 6 * vel**2 / Q("3.5") < 2
    assert 6 * vel**2 / (Q("2.5") * Q("3.5")) < Q(".75")
    f = 3000 * Q(".75") * eps + 80
    assert f / (1 + beta) < 65 and f / (beta * (1 + beta)) < 260
    factor = common + (300 * Q(".75") + 65 * vel + 260 * 29) * eps
    assert 29 / ((Q("1.5") + beta) * r - factor) < 20

    # Error integrals.
    assert Q(81, 4) / (1 - rho) < 21
    assert 21 * Q(".75") / (1 + 2 * beta) < 11
    assert 6 * (1 + 260 * 20 * eps) * vel**2 / (1 + 2 * beta) < 5
    assert 12 * vel**2 / (1 + 2 * beta) < 9
    assert 2 * (1 + rmax) < Q("2.1")
    assert all(
        Q("1.001") * c < b
        for c, b in zip([3, Q(16, 3), Q(128, 9), Q(8, 9)], [4, 6, 15, 1])
    )
    assert 26 / (1 + beta) < 21


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
    print("PASS uniform tail constants and first-variation bounds")
