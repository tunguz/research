"""Algebra checks for adaptive_limits.md. The analytic estimates are separate."""

import sympy as s


def zero(expr):
    assert s.simplify(expr) == 0, expr


def angular_scaling():
    a, b, u, w = s.symbols("a b u w", positive=True)
    m = (1 + a * b) / 3  # b=d²
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    vol = 2 * m**3 * (1 - m)
    gD, pD = 1 - 2 * m, (1 - m) ** 2
    zero(K.subs(b, 0) - s.Rational(32, 729))
    zero(s.limit(s.diff(s.log(K), a) / b**2, b, 0) + 15 * a / 2)
    zero(s.limit(s.diff(s.log(vol), a) / b, b, 0) - s.Rational(5, 2))
    zero(s.limit(s.log(gD**2 * pD / vol) / b, b, 0) + 15 * a / 2)
    zero(s.limit(s.log(gD / m) / b, b, 0) + 3 * a)
    zero((a * u + u**2 / 5).subs(u, w - 5 * a / 2) - w**2 / 5 + 5 * a**2 / 4)
    H = u * s.sqrt(a + 2 * u / 15)
    zero(H * s.diff(H, u) - a * u - u**2 / 5)
    zero(s.diff(H, a) - 5 * s.diff(H, u) / 2 + 5 * a / (2 * s.sqrt(a + 2 * u / 15)))


def wronskians():
    q, y, z, w, a = s.symbols("q y z w a")
    f = w**2 / 5 - 5 * a**2 / 4
    q2 = s.diff(f, w) * q
    y2 = s.diff(f, w) * y + s.diff(f, a)
    z2 = s.diff(q2, w) * y + s.diff(q2, q) * z
    zero(q * y2 - q2 * y + 5 * a * q / 2)
    zero(q * z2 - q2 * z - 2 * q**2 * y / 5)


def corrected_action():
    q, R, Rt, x, y, k = s.symbols("q R Rt x y k")

    def dt(f):
        return (
            s.diff(f, q) * R * q / 2
            + s.diff(f, R) * Rt
            + s.diff(f, x) * (R * x + k * y)
            + s.diff(f, y) * (-k * x - 3 * R * y / 2)
        )

    action = q * (x**2 + y**2 + 5 * R * x * y / (2 * k))
    zero(dt(action) - 5 * q * Rt * x * y / (2 * k))
    zero(dt(q * (x**2 - y**2)) - q * (4 * k * x * y + 5 * R * (x**2 + y**2) / 2))
    zero(dt(x * y) - k * (y**2 - x**2) + R * x * y / 2)
    zero(y**2 / q - ((x**2 + y**2) / q + (dt(x * y / q) + R * x * y / q) / k) / 2)
    d, m, C, B = s.symbols("d m C B", positive=True)
    eta = s.symbols("eta", real=True)
    corr = s.cos(eta) * (-B * s.sin(eta) / C)
    zero(corr + corr.subs(eta, -eta))
    # State inverse, linear mode at P=0.
    v, h = s.symbols("v h")
    eq = C * y + 2 * d * R * x - (2 * m - 4) * v - d**4 * v**3 + d**3 * R * v**2
    vlin = -(C * y + 2 * d * R * x) / (4 - 2 * m)
    zero(
        s.diff(eq.subs({x: h * x, y: h * y, v: h * vlin}, simultaneous=True), h).subs(
            h, 0
        )
    )


def angular_derivatives():
    E, F, d, om, A, z, I, zt = s.symbols("E F d omega A z I zt", positive=True)
    # Leading pressure sum = 2 Iz² - A(E+F). E and F are e^(-T_L),e^(-T_R).
    eq = 2 * I * z**2 - A * (E + F)
    change = (
        s.diff(eq, E) * (-d * E / om)
        + s.diff(eq, F) * (d * F / om)
        + s.diff(eq, z) * zt
    )
    z_theta = s.solve(change, zt)[0].subs(I, s.solve(eq, I)[0])
    zero(z_theta / z + (d / (2 * om)) * (E - F) / (E + F))
    zero(z_theta / z - d / (2 * om) + d * E / (om * (E + F)))
    # Central fixed-K flux at R=0, q=1, physical sqrt(Q)=1/d.
    P, V, ut, Pt, ft = s.symbols("P V ut Pt ft")
    flux = (
        2 * d**3 * Pt
        + 6 * d**2 * (V - d * P / 2) * d**2 * (ft - ut / 2)
        + d**3 * P / 2 * d**2 * ut
    ) / d
    zero(
        flux / d**2
        - (2 * Pt + 6 * d * (V - d * P / 2) * (ft - ut / 2) + d**2 * P * ut / 2)
    )


def selected_moments():
    """The fixed second derivative test and the two selected-coordinate turns."""
    g, p, D, A, B, C, beta = s.symbols("g p D A B C beta")
    S = 2 * (1 - g) * (p - g) - D
    P = 2 * (1 - g) * p
    X = -2 * g * (p + 1 - 2 * g)
    grad = s.Matrix([beta * S + g * S.diff(g), p * S.diff(p), D * S.diff(D)])
    zero(grad.dot(s.Matrix([0, D, P])))
    IL, IJ = (4 * B + A - C) / 3, (2 * B + 2 * A + C) / 3
    N = s.Matrix([IJ - 2 * A, IL - IJ, IJ])
    minors = N.cross(grad)
    zero(minors[0] + D * (IL - IJ) + P * IJ)
    zero(minors[1] - (-2 * D * A + (beta * S + X + D) * IJ))
    t, rho, d, w = s.symbols("t rho d w")
    b = rho * s.sin(2 * t)
    dr = -2 * d / (1 - b**2)
    zero(
        1 + s.diff(s.log((1 + b) / (1 - b)), t) / dr - (1 - 2 * rho * s.cos(2 * t) / d)
    )
    V = s.Function("V")(w)
    zero((V - w * V.diff(w)).diff(w) + w * V.diff(w, 2))


if __name__ == "__main__":
    for check in (
        angular_scaling,
        wronskians,
        corrected_action,
        angular_derivatives,
        selected_moments,
    ):
        check()
        print("PASS", check.__name__)
