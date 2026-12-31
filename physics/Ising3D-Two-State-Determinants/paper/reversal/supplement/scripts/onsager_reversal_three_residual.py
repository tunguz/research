"""Verify the tensor change of variables and the resultant-free residual exclusion."""

from fractions import Fraction

import sympy as sp
from flint import fmpz, fmpz_mat, nmod_mat

from scripts.pressure import PRESSURE
from scripts.onsager_reversal import RING, ZERO, a, b, d, g, i, row_trace


def verify_tensor():
    x, b, p, e, q, gamma, j, X, Q = sp.symbols("x b p e q gamma j X Q")
    a, c, alpha, f = 1 + x, 1 - x, 2 * x, (1 - x) ** 2 / 2
    d, g, i = x + p + j / 2, b + q, gamma / 2 - q + 2 * e
    beta, theta = x**2 + j, g - i
    delta = d + e - a * b + g
    xi = beta + d - f - alpha * b + theta
    F = (
        1
        + (a**2 - 2 * d - 2 * theta) * X
        + beta * (4 * delta - 2 * xi + beta) * X**2
        - (a - b + (beta * (a - b) + alpha * (2 * delta - xi)) * X) * Q
        + delta * Q**2
    )
    H = (
        1
        + (a**2 - 2 * d) * X
        + beta * (2 * d + 2 * f - beta + 8 * e) * X**2
        - (a + (beta * c + alpha * (d + f + 4 * e)) * X) * Q
        + (d + 2 * e) * Q**2
    )
    D = 1 + X - Q
    Y = 1 + x**2 * X - x * Q
    tau = 1 - X
    P = (2 * p + 8 * e) * X
    U = b * (tau - D) + gamma * X
    if sp.expand(
        H
        - D * Y
        - P * (Y + j * X)
        - (p + 2 * e) * (Q**2 - 4 * X)
        - j * (tau**2 + D**2 - 2 * D) / 2
    ):
        raise ArithmeticError("incorrect H")
    if sp.expand(F - H - U * (Y + j * X) - (q - e) * (Q**2 - 4 * X)):
        raise ArithmeticError("incorrect U")
    return True


def equations():
    """Use the original ring variables a,b,d,g,i as A,B,U,V,Y respectively."""
    rows = {}
    for n, t in row_trace(16).items():
        if n < 4:
            continue
        # Clear both denominators at r=(1-x)/2, h=(1+2U-x^2)/2.
        f = RING.from_dict(
            {u: int(v) << (n - u[2] - u[6]) for u, v in t.to_dict().items()}
        ).compose(1 + a, ZERO, 1 - a, a + d, ZERO, g, 1 + 2 * d - a * a, -g)
        z = f // (1 << n)
        if z * (1 << n) != f:
            raise ArithmeticError("nonintegral specialization")
        w = ZERO
        for u, v in z.to_dict().items():
            m, h, r = u[0], u[3], u[5]
            ell = n - m - 2 * h - 2 * r
            if not (0 <= ell <= m and (m - ell) % 2 == 0 and sum(u) == m + h + r):
                raise ArithmeticError("unexpected residual support")
            w += v * a ** ((m - ell) // 2) * b**ell * d**h * g**r
        rows[n] = w
    return rows


def monomials(n, k=5):
    if k == 1:
        yield (n,)
    else:
        for j in range(n + 1):
            for tail in monomials(n - j, k - 1):
                yield (j,) + tail


def terms(f, n):
    out = {}
    for m, v in f.to_dict().items():
        if sum(m) != n or m[2] or m[4] or m[6]:
            raise ArithmeticError("unexpected degree or variable")
        out[tuple(map(int, (m[0], m[1], m[3], m[5], m[7])))] = int(v)
    return out


def pivots(matrix):
    echelon, rank = matrix.rref(inplace=True)
    p = 0
    out = []
    for j in range(rank):
        while not echelon[j, p]:
            p += 1
        out.append(p)
        p += 1
    return out


def verify():
    verify_tensor()
    rows = equations()
    ids = {m: j for j, m in enumerate(monomials(12))}
    polys = []
    for n in range(6, 17, 2):
        z = Fraction(n * PRESSURE[n // 2], 12)
        if z.denominator != 1:
            raise ArithmeticError("nonintegral pressure ratio")
        eq = terms(rows[n] - rows[4] * int(z) * i ** (n // 2 - 2), n // 2)
        for t in monomials(12 - n // 2):
            polys.append({ids[tuple(x + y for x, y in zip(m, t))]: v for m, v in eq.items()})
    target = {ids[m]: v for m, v in terms(rows[4] ** 6, 12).items()}
    # Use the field only to select a square submatrix.
    mat = nmod_mat(len(polys), len(ids), 1009)
    for j, row in enumerate(polys):
        for k, v in row.items():
            mat[j, k] = v
    generators = pivots(mat.transpose())
    coordinates = pivots(mat)
    dim = len(generators)
    matrix = fmpz_mat(dim, dim)
    rhs = fmpz_mat(dim, 1)
    idx = {j: c for c, j in enumerate(coordinates)}
    for j in coordinates:
        rhs[idx[j], 0] = target.get(j, 0)
    for c, k in enumerate(generators):
        for j, v in polys[k].items():
            if j in idx:
                matrix[idx[j], c] = v
    coeffs = matrix.solve(rhs)
    # Clear all denominators and recheck the identity over Z at every monomial.
    den = fmpz(1)
    for j in range(dim):
        den = den.lcm(coeffs[j, 0].denominator)
    out = [fmpz(0)] * len(ids)
    for c, k in enumerate(generators):
        coeff = coeffs[c, 0] * den
        if coeff.denominator != 1:
            raise ArithmeticError("uncleared denominator")
        for j, v in polys[k].items():
            out[j] += v * coeff.numerator
    if not den or any(v != den * target.get(j, 0) for j, v in enumerate(out)):
        raise ArithmeticError("residual certificate failed")
    return len(polys), len(ids), dim, den.bit_length()


if __name__ == "__main__":
    print("Verified residual identity", verify())
