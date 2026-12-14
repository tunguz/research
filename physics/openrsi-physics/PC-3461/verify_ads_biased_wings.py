"""Symbolic checks of local formulas in ADS_BIASED_WINGS.md.

No shooting, topological inference, or certification of root counts is done here.
"""

import sympy as s


def check(expression):
    assert s.cancel(expression) == 0, expression


def check_bias():
    # Logarithmic derivative of the weighted deficit on the planar critical set.
    a, b, c, t, ell_r = s.symbols("a b c t ell_r")
    upper, gap, maximum = [s.Function(name)(t) for name in ("Uplus", "Delta", "M")]
    weight = (t - a) * (b - t) * s.exp(c * t) / gap
    deficit = upper - maximum
    biased = weight * deficit
    m_t = 2 * (1 + ell_r) / 3
    bias = (
        (m_t - upper.diff(t)) / deficit + gap.diff(t) / gap - 1 / (t - a) + 1 / (b - t)
    )
    log_derivative = biased.diff(t).subs(maximum.diff(t), m_t) / biased
    check(log_derivative + bias - c)
    # At both cuts the explicit residual contributes +1 to -(t-e) C.
    poles = -1 / (t - a) + 1 / (b - t)
    for endpoint in (a, b):
        check(s.limit(-(t - endpoint) * poles, t, endpoint) - 1)
    check(s.diff(s.log(weight * gap), t, 2) + 1 / (t - a) ** 2 + 1 / (t - b) ** 2)


def check_upper_pole():
    m = s.symbols("m", positive=True)
    # At the upper pole, D = D_h = 0 and G=m.
    L, J = s.symbols("L J")
    at_pole = s.solve([6 * m + L + J - 4, 6 * m - 3 * L + 3 * J], (L, J), dict=True)[0]
    dhh = (6 * m + 9 * L + 9 * J).subs(at_pole)
    du = (3 * m - (L + J) / 2).subs(at_pole)
    check(du - 2 * (3 * m - 1))
    check(dhh / 6 - (6 - 8 * m))
    # At p=0 the terminal mode norm controls the quadratic deficit.
    eta, y, deficit, eps = s.symbols("eta y deficit eps")
    u, h = -(eps**2) * deficit, eps * eta
    energy = (
        6 * m * s.exp(u / 2 + h)
        + L * s.exp(-u / 2 - 3 * h)
        + J * s.exp(-u / 2 + 3 * h)
        - 4
        + 3 * eps**2 * y**2
    )
    check(
        energy.diff(eps, 2).subs(eps, 0).subs(at_pole) / 2
        + du * deficit
        - dhh * eta**2 / 2
        - 3 * y**2
    )


def check_envelope():
    # A continuation of the cut angle derivative uses p_i = P_s - f.
    # L records the positive terminal sensitivity to p_i.
    ps, p0, ft, ut, upper, sensitivity = s.symbols("Ps_t P0_t f_t U_t Uplus_t L")
    actual = upper - (ut + sensitivity * (ps - ft))
    mixed = upper - (ut + sensitivity * p0) - sensitivity * (ps - p0) + sensitivity * ft
    check(actual - mixed)

    # Higher tangency when the orbit's y vanishes at the maximum.
    p, r, y, G, Dh = s.symbols("p r y G Dh")
    flow = {
        p: r * p / 2 - p**2 / 4 - 3 * y**2,
        y: -r * y / 2 - Dh / 6,
        r: 6 * G - 2 - r**2 / 2,
        Dh: s.Symbol("Dh_s"),
        G: G * (p / 2 + y),
    }

    def advance(expression):
        return sum(
            velocity * expression.diff(variable) for variable, velocity in flow.items()
        )

    at_center = {p: 0, y: 0}
    first = advance(p)
    second = advance(first)
    third = advance(second)
    check(first.subs(at_center))
    check(second.subs(at_center))
    check(third.subs(at_center) + Dh**2 / 6)

    # The (p,s) reduction contributes no Schur correction in w=(t,r).
    lam, gpp, gtp, grp = s.symbols("Lambda gpp gtp grp")
    local = s.Matrix([[gpp, lam], [lam, 0]])
    cross = s.Matrix([[gtp, 0], [grp, 0]])
    check(local.det() + lam**2)
    assert cross * local.inv() * cross.T == s.zeros(2)


def check_regular_cut():
    v, vx, Q, Qx, Qxx, shift, beta, A, dQx = s.symbols("v vx Q Qx Qxx shift beta A dQx")
    d1 = vx + v * Qx / (2 * Q)
    dh = v * shift
    dv = vx * shift - v * beta
    dQ = Qx * shift + 2 * Q * beta
    T = (v * dh + d1 * (dv + v * dQ / (2 * Q))) / (v**2 + d1**2)
    check(T - shift)
    check(T.subs(v, 0) - shift)
    check(dQ - Qx * T - 2 * Q * beta)
    N = dQx - Qxx * shift
    ell_r = shift / N
    check((2 * (1 + ell_r) - 3 * A) * N - (2 - 3 * A) * N - 2 * shift)


def check_scalar_modes():
    d, z = s.symbols("d z")
    for m in (0, 1):
        v = d * z**m
        u = s.integrate(3 * v**2, z)
        dh = s.integrate(z * v, z)
        dU = s.integrate(s.integrate(6 * z * v**2, z), z)
        w = v / u
        er = dh - w * dU
        check(er - d * z ** (m + 2) / (6 if m == 0 else 30))
        # Volume x increases as remaining distance z decreases.
        check(-w.diff(z) * er + w * er.diff(z) - s.Rational(1, 6))
    A, ell_r = s.symbols("A ell_r")
    check(
        (2 - 3 * A) * (-s.Rational(1, 6))
        - 2 * ell_r / 6
        + (2 * (1 + ell_r) - 3 * A) / 6
    )


if __name__ == "__main__":
    check_bias()
    check_upper_pole()
    check_envelope()
    check_regular_cut()
    check_scalar_modes()
    print(
        "Verified bias, upper-pole, envelope, regular cut, and scalar moment formulas."
    )
