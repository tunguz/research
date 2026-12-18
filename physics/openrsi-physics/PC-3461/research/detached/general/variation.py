"""Polynomial checks for variation.md. No integrations or external data."""

import sympy as s

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def check():
    # Variables and first three jets at a common cut in the volume coordinate.
    Q, R, u, v, G, D, H, J, T, A, e, X, c = s.symbols("Q R u v G D H J T A e X c")
    # H = D_h/6, J = D_hh/6. A = T', X = e'.
    du = -(u**2) / 4 - 3 * v**2
    dv = (-H - R * v) / Q
    w = v / u
    jet = {
        Q: R,
        R: 6 * G - 2,
        u: du,
        v: dv,
        G: G * (u / 2 + v),
        H: (G - H / 2) * u + J * v,
        T: A,
        A: -6 * w * X,
        e: X,
    }

    def diff(f):
        return s.cancel(sum(s.diff(f, t) * z for t, z in jet.items()))

    dQ = R * T - 2 * Q * A - 6 * Q * w * e + c / u
    dU = u * T
    dh = e + v * T
    assert (
        s.cancel(u * dQ + 2 * Q * diff(dU) - (R - Q * u / 2) * dU + 6 * Q * v * dh - c)
        == 0
    )
    # Linearized U equation with T'' = -6 w e'.
    assert s.cancel(diff(diff(dU)) + u * diff(dU) / 2 + 6 * v * diff(dh)) == 0
    dQv = v * dQ + Q * diff(dh)
    assert s.cancel(dQv + H * T + Q * v * A - Q * X + 6 * Q * v * w * e - c * w) == 0
    V = J - 6 * diff(Q * v * w)
    jet[X] = -(R * X + V * e + c * diff(w)) / Q
    assert s.cancel(diff(dQv) + (G - H / 2) * dU + J * dh) == 0
    V2 = 6 - 8 * G + 2 * diff(Q * (u + du / u))
    assert (
        s.cancel(
            (V - V2)
            .subs({J: 6 - 8 * G + 3 * D / 2, D: R * u + Q * du}, simultaneous=False)
            .subs(D, R * u + Q * du)
        )
        == 0
    )
    print("PASS conserved variation, inhomogeneous scalar and potential identities")

    # The exterior derivative restricted to zero-flux variations.
    B, f, Y = s.symbols("B f Y")

    def skew(a, b):
        def other(z):
            return z.xreplace({A: B, e: f, X: Y})

        return a * other(b) - b * other(a)

    a = {T: 0, c: 0}
    form = skew(dQ.subs(a), u * A) + 6 * skew(dQv.subs(a), e)
    assert s.cancel(form - 6 * Q * (X * f - Y * e)) == 0
    print("PASS alternating form and scalar Wronskian")

    # The angle ellipse, arbitrary slope and the singular end residues.
    tau, k, r, length, dk, dl, dtau = s.symbols("tau k r length dk dl dtau")
    a = 1 - s.cos(tau) + s.sin(tau) / s.sqrt(3)
    b = -2 * s.sin(tau) / s.sqrt(3)
    assert s.trigsimp(2 * (2 * a + b) - (2 * a + b) ** 2 / 2 - 3 * b**2 / 2) == 0
    IG = (2 * length - k - r) / 6
    IL = 2 * length - 2 * IG - k * a
    IJ = 2 * length - 4 * IG - k * (a + b)

    def dot(f):
        return (
            dk * s.diff(f, k) + dl * s.diff(f, length) + dtau * s.diff(f, tau)
        ).subs(tau, 0)

    dL, dJ = dot(IL), dot(IJ)
    assert s.expand(2 * dJ - dL - dk - s.sqrt(3) * k * dtau) == 0
    assert s.expand(dJ - (2 * dl + 2 * dk) / 3 - k * dtau / s.sqrt(3)) == 0
    # Columns are log g, log p, log d. Rows are U_L, h_L and log K.
    chart = s.Matrix([[2, 1, 0], [0, -s.Rational(1, 2), 0], [1, 1, 1]])
    grad = s.Matrix([[-dk, 2 * s.sqrt(3) * k * dtau, dJ]]) * chart
    assert (grad - s.Matrix([[dJ - 2 * dk, dL - dJ, dJ]])).applyfunc(
        s.expand
    ) == s.zeros(1, 3)
    print(
        "PASS slope scaling, both cap residues and the three independent jet derivatives"
    )

    special = {dl: -dk / 2, dtau: -dk / (s.sqrt(3) * k)}
    assert s.expand(dL.subs(special)) == s.expand(dJ.subs(special)) == 0
    R1, F1, B1 = -k, -k * a, -k * (a + b)
    H1 = (4 * R1 + 2 * length) / 3 - F1
    H2 = (R1 + 2 * length) / 3 + F1 - B1
    H3 = (-2 * R1 + 2 * length) / 3 + B1
    assert [s.expand(dot(x).subs(special)) for x in (H1, H2, H3)] == [-2 * dk, 0, 0]
    assert [
        s.expand(dot(x).subs(special))
        for x in ((2 * a - b) / (1 + b - a), -3 * b / (1 + b - a))
    ] == [-4 * dk / (3 * k), -2 * dk / k]
    print("PASS compensating endpoint atom and signs of both logarithmic residues")

    # Calibration on the whole homogeneous family.
    m, n, z, t = s.symbols("m n z t")
    b = 1 - 3 * m
    a = m / (4 - 2 * m)
    degree = (6 - 8 * m) / b
    assert s.cancel(a * b * (degree - 2) - m) == 0
    logk = s.log(8 * m**3 * (1 - m) ** 2 * (1 - 2 * m))
    h = -s.log(2 * m * (1 - m)) / 2
    U = 2 * s.log(m) - 2 * h
    dt = (1 - m) * (1 - 2 * m) / ((2 - m) * (3 - 4 * m))
    assert s.cancel(s.diff(h, m) + a * s.diff(U, m) + dt * s.diff(logk, m)) == 0
    assert (
        s.cancel(
            degree.subs(m, (n * n + 7 * n + 6) / (3 * n * n + 21 * n + 28))
            - (n + 3) * (n + 4)
        )
        == 0
    )
    assert s.cancel(degree - 6 - 10 * m / b) == 0
    j = s.symbols("j", integer=True, positive=True)
    # Recurrence for b_j=j*a_j in the regular series at t=0.
    assert (
        s.cancel(
            (j + 1) / j * (j * (j + 1) - degree) / (j + 1) ** 2
            - (1 - degree / (j * (j + 1)))
        )
        == 0
    )
    # Telescoping normalizing factors in the product for b_j.
    nu = s.symbols("nu")
    assert (
        s.cancel(1 - nu * (nu + 1) / (j * (j + 1)) - (1 - nu / j) * (1 + nu / (j + 1)))
        == 0
    )
    for deg in range(3, 25):
        p = s.legendre(deg, 1 - 2 * t)
        assert (
            s.expand(s.diff(t * (1 - t) * s.diff(p, t), t) + deg * (deg + 1) * p) == 0
        )
    print(
        "PASS homogeneous forcing, all resonance indices, series product and 22 Legendre checks"
    )


if __name__ == "__main__":
    check()
