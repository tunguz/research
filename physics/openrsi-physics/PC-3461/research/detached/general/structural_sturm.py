"""Exact identities for structural_sturm.md. Run with Python and SymPy."""

import sympy as sp

x = sp.symbols("x", real=True)


def dx(f):
    return sp.diff(f, x)


def check_conjugation():
    Q, V, A, y, b = [sp.Function(name)(x) for name in "QVAyb"]

    def J(f):
        return dx(Q * dx(f)) + V * f

    B = J(1 / A) / A
    assert sp.expand(J(y / A) / A - dx(Q * dx(y) / A**2) - B * y) == 0
    e = y / A
    assert sp.expand(dx(Q * (dx(b) * e - b * dx(e))) - J(b) * e + b * J(e)) == 0
    print("PASS scalar conjugation and forcing bracket")


def model(m):
    # Singular test equations with the two possible interior exponents.
    Q = 1 - x**2
    A = x**m
    sigma = A**2 / Q
    phase_correction = sum(x ** (2 * j + 1) / (2 * j + 1) for j in range(m))
    assert sp.cancel(1 / Q - dx(phase_correction) - sigma) == 0
    d = sp.Symbol("d")
    F = sp.Symbol("F")
    # d represents xi' and F the regular spectral potential.
    V = sp.cancel(A**2 * d * F - A * dx(Q * dx(1 / A)))
    assert sp.limit(V * x**2, x, 0) == -m * (m + 1)

    def J(y):
        return dx(Q * dx(y)) + V * y

    assert sp.cancel(J(1 / A) / A - d * F) == 0
    # Test the jet depths. For d=O(x^(2m)), errors of order
    # x^(3m+2) before applying J leave regular transformed quotients.
    c = sp.Symbol("c")
    z = sp.cancel(J(c * x ** (3 * m + 2)) / A / x ** (2 * m))
    assert sp.limit(z, x, 0) == c * ((3 * m + 2) * (3 * m + 1) - m * (m + 1))
    print("PASS interior pole order", m)


def check_legendre():
    # N=4, F=20+x/2, M=P4. Exact rational Gram bound.
    N = 4

    def integrate(y):
        p = sp.Poly(y, x)
        return sum(2 * v / (k + 1) for (k,), v in p.terms() if not k % 2)

    basis = [
        sp.sqrt(sp.Rational(2 * i + 1, 2)) * sp.legendre(i, x) for i in range(N + 1)
    ]
    for j, v in enumerate(basis):
        assert sp.expand(dx((1 - x**2) * dx(v)) + j * (j + 1) * v) == 0
    M = sp.legendre(N, x)
    c = N * (N + 1)
    C = sp.Rational(1, 2)
    F = c + C * x
    mat = sp.Matrix(
        N + 1,
        N + 1,
        lambda i, j: (j * (j + 1) if i == j else 0)
        - integrate(basis[i] * basis[j] * F),
    )
    row = sp.Matrix([[integrate(M * u) for u in basis]])
    tau2 = C * C * (C * C + integrate(M * M)) / ((N + 1) * (N + 2) - c - C) ** 2

    def passes(A):
        H = A.T * A - sp.eye(N + 1) * tau2
        return all(H[:j, :j].det() > 0 for j in range(1, N + 2))

    assert passes(mat.col_join(row))
    A = mat.col_join(row)
    columns = [F * v for v in basis] + [-M]
    tails = [sp.expand(f - sum(integrate(f * g) * g for g in basis)) for f in columns]
    S = sp.Matrix(N + 2, N + 2, lambda i, j: integrate(tails[i] * tails[j]))
    assert S.rank() == 1
    gap = (N + 1) * (N + 2) - c - C
    lower = gap**2 * A.T * (sp.eye(N + 2) + S).inv() * A - S[:-1, :-1]
    assert all(lower[:j, :j].det() > 0 for j in range(1, N + 2))
    # Constant F=c is resonant, so the gap without the moment vanishes.
    diag = sp.diag(*[i * (i + 1) - c for i in range(N + 1)])
    assert diag.rank() == N and diag.col_join(row).rank() == N + 1
    print("PASS exact finite matrix test on Legendre models")


def check_cosine():
    r, rs, c, a, V = sp.symbols("r rs c a V")
    # c=cot(alpha s). p is the logarithmic derivative of A.
    p = r / 4 - a * c / 2
    ps = rs / 4 + a * a * (1 + c * c) / 2
    assert sp.expand(r / 2 - 2 * p - a * c) == 0
    assert (
        sp.expand(
            (V - ps + p * p - r * p / 2) / a**2
            - ((V - rs / 4 - r * r / 16) / a**2 - (2 + c * c) / 4)
        )
        == 0
    )
    print("PASS proper distance Legendre coefficient")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_conjugation()
    model(1)
    model(2)
    check_legendre()
    check_cosine()
