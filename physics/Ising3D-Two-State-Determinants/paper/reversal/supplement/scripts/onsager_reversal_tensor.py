"""An independent check of the determinant compression."""

from random import Random

import sympy as sp


def check(trials=8):
    rng = Random(19461)
    I = sp.eye(2)
    t = sp.Symbol("t")
    for _ in range(trials):
        A, B, C = [sp.Matrix(2, 2, [rng.randint(-5, 5) for k in range(4)]) for j in range(3)]
        z = rng.sample(range(2, 19), 3)
        phases = [y for j in z for y in (sp.Integer(j), sp.Rational(1, j))]
        W = sp.diag(*phases)
        T = sp.BlockMatrix(
            [[A if j == k else C if j // 2 == k // 2 else B for k in range(6)] for j in range(6)]
        ).as_explicit()
        char = (sp.kronecker_product(W, I) * T).charpoly().all_coeffs()
        original = sum(x * t**j for j, x in enumerate(char))
        K = A - C
        R = A - B
        e = B.det()
        S = [sp.Integer(j) + sp.Rational(1, j) for j in z]
        D = (I - t**2 * K**2).det()

        def f(X, s, K=K):
            return (I - t * s * X + t**2 * K * (2 * X - K)).det()

        F = [f(R, s) for s in S]
        H = [f(A, s) + 2 * e * t**2 * (s * I - 2 * t * K).det() for s in S]
        formula = sp.prod(F)
        for j, k, l in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            formula += (H[j] - F[j]) * F[k] * F[l] - e * t**2 * D * (S[j] - S[k]) ** 2 * F[l]
        if sp.expand(original - formula) != 0:
            raise ArithmeticError("wrong determinant compression")
    return True


def scalars():
    t, Z = sp.symbols("t Z")
    X = t * t
    A, B, C = [sp.Matrix(2, 2, sp.symbols(x + "0:4")) for x in "ABC"]
    K = A - C
    R = A - B
    alpha = K.trace()
    beta = K.det()
    rho = R.trace()
    delta = R.det()
    theta = (K * B).trace()
    a = A.trace()
    b = B.trace()
    c = C.trace()
    d = A.det()
    e = B.det()
    f = C.det()
    xi = beta + d - f - alpha * b + theta
    I = sp.eye(2)
    F = (I - Z * R + X * K * (2 * R - K)).det()
    H = (I - Z * A + X * K * (2 * A - K)).det() + 2 * e * (Z * I - 2 * X * K).det()
    D = (I - X * K**2).det()
    Fref = (
        1
        + (a**2 - 2 * d - 2 * theta) * X
        + beta * (4 * delta - 2 * xi + beta) * X**2
        - (rho + (beta * rho + alpha * (2 * delta - xi)) * X) * Z
        + delta * Z**2
    )
    Href = (
        1
        + (a**2 - 2 * d) * X
        + beta * (2 * d + 2 * f - beta + 8 * e) * X**2
        - (a + (beta * c + alpha * (d + f + 4 * e)) * X) * Z
        + (d + 2 * e) * Z**2
    )
    Dref = 1 + (2 * beta - alpha**2) * X + beta**2 * X**2
    for expr in (D - Dref, F - Fref + X * (c**2 - 2 * f), H - Href + X * (c**2 - 2 * f)):
        q = sp.expand(expr)
        if q != 0:
            raise ArithmeticError(q)
    return True


if __name__ == "__main__":
    print("Generic scalar identities", scalars())
    print("Direct determinant comparisons", check())
