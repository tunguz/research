"""Check the angular gap, its leading coefficient and endpoint balance with SymPy."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def zero(x):
    assert sp.cancel(x) == 0, x


def check_gap():
    k, r, x, u, h = sp.symbols("k r x u h", real=True)
    m0, a0 = (2 - k - r) / 6, (k - r) / 2
    g0 = m0 + a0 * (2 * x - 1)
    zero(g0.subs(x, 0) - (1 + r - 2 * k) / 3)
    ang0 = 8 * m0 * (m0**2 - a0**2) * (1 - 2 * m0) * ((1 - m0) ** 2 - a0**2)
    z = (1 + r) / 3
    zero(ang0.subs(k, 0) - 8 * z**3 * (1 - z) ** 2 * (1 - 2 * z))
    zero((1 - 2 * r) / 3 - (1 - 2 * z))
    # H = log G/G0, u = log(G^2 P / (G0^2 P0)).
    log_p = u - 2 * h
    log_L = log_p - h
    zero(h - log_L - (4 * h - u))
    zero(-3 * log_p - (6 * h - 3 * u))
    X, Y, t = sp.symbols("X Y t")
    length = (1 + t * X) ** sp.Rational(1, 2) * (1 + t * Y) ** sp.Rational(1, 6)
    quad = sp.diff(length, t, 2).subs(t, 0) / 2
    zero(quad - ((X / 2 + Y / 6) ** 2 - X**2 / 2 - Y**2 / 6) / 2)
    zero(quad.subs({X: 4, Y: 6}) + sp.Rational(5, 2))
    zero(sp.diff(1 - (1 - 5 * t / 2) ** 6, t).subs(t, 0) - 15)
    # Recovering the large-slope limit introduces no upper-root degeneracy.
    hom = 8 * x**3 * (1 - x) ** 2 * (1 - 2 * x)
    zero(sp.diff(hom, x) + 8 * x**2 * (x - 1) * (3 * x - 1) * (4 * x - 3))


def check_transfer():
    g = sp.symbols("gamma", positive=True)
    m = (1 + g * g) / 3
    omega2 = (25 - 35 * m) / 4
    omega = sp.sqrt(omega2)
    M = sp.Matrix([[2 * g, 1], [-10 * m, -3 * g]])
    I = sp.eye(2)
    B = M + g * I / 2

    def clear(matrix):
        for entry in matrix:
            zero(entry)

    clear(B**2 + omega2 * I)
    D = sp.Matrix([[1, 0]]) * (M**2 - g * M).inv()
    C = D.col_join(D * B / omega)
    clear(C * B - omega * sp.Matrix([[0, 1], [-1, 0]]) * C)
    zero((C.det() * omega).cancel() - 1 / (M**2 - g * M).det())
    Y = D.col_join(D * M)
    clear(
        Y * B
        - sp.Matrix([[g / 2, 1], [0, 3 * g / 2]]) * Y
        - sp.Matrix([[0, 0], [1, 0]])
    )
    # Check the identity against the explicit leading cosine solution.
    h, v = sp.symbols("h v")
    h2 = -g * v - (omega2 + g**2 / 4) * h
    first = h2 - g * v
    first_s = first.diff(h) * v + first.diff(v) * h2
    second = first_s - 2 * g * first
    clear(C * sp.Matrix([first, second]) - sp.Matrix([h, (v + g * h / 2) / omega]))


def check_balance():
    # Local angle derivative on the limiting central arc (equation (2)).
    x, y, d = sp.symbols("x y d", positive=True)
    b, db = sp.symbols("b db", real=True)

    def prime(f):
        return (
            -d * x * f.diff(x) / (1 + b) + d * y * f.diff(y) / (1 - b) + db * f.diff(b)
        )

    left = (1 + b) * x * (x + y)
    right = (1 - b) * y * (x + y)
    z = (x - y) / (x + y)
    zero(prime(z) + d * (1 - z**2) / (1 - b**2))
    zero((prime(left) / left - prime(right) / right) / 2 - (db - d) / (1 - b**2))
    zero(prime(x) / x - prime(y) / y + 2 * d / (1 - b**2))
    norm2 = left + right
    zero(norm2 - (x + y) ** 2 * (1 + b * z))
    B = b * (1 - z**2) - (1 - b**2) * (2 - db / d) * z
    zero(prime(norm2) / norm2 * (1 + b * z) * (1 - b**2) / d - B)

    # Uniform margins in (3)-(4). Bound the exponential by its Taylor sum.
    F = sp.Rational
    k0 = F(19, 10)
    pi0 = F(31, 10)
    assert 2 < k0 * pi0 and k0**2 < F(15, 4)
    e_lower = sum((k0 * pi0) ** j / sp.factorial(j) for j in range(17))
    u, v, w = F(1, 100), F(1, 25), F(1, 8)
    assert 2 / e_lower < u and 1 - u**2 > F(99, 100) ** 2
    assert 4 * k0 / e_lower / F(99, 100) < v
    assert 8 * k0**2 / e_lower / F(99, 100) ** 2 < w
    p, p1 = F(195, 100), F(13, 100)
    assert (1 - u**2) * (2 - v) > p
    assert 2 * u * v * (2 + v) + w < p1
    assert p / 20 > u
    assert (p - 2 * u / 10) * F(99, 100) - v - p1 / 10 > 1
    # exp(.15) lies between 1+.15 and 1/(1-.15).
    a = F(15, 100)
    assert F(1, 20) < a / (2 + a) < a / (2 - a) < F(1, 10)


if __name__ == "__main__":
    check_gap()
    check_transfer()
    check_balance()
    print(
        "PASS affine slopes, upper root, angular Taylor coefficient, oscillator transfer and balance margins."
    )
