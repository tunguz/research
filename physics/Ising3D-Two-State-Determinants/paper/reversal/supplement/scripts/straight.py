from functools import lru_cache
from itertools import product
from math import comb, factorial, prod

import sympy as s

R, D, C = s.symbols("R D C")


@lru_cache(None)
def H(n, l, E):
    if l == 0:
        return int(n == 0)
    return sum(
        comb(2 * r + l - 1, l - 1)
        * comb(2 * r, r)
        * R**r
        * (-R - E) ** (n - r)
        * comb(n + r + l - 1, n - r)
        for r in range(n + 1)
    )


@lru_cache(None)
def diag(n, E):
    return -sum(
        s.Rational(comb(n + r, 2 * r) * comb(2 * r, r), n + r)
        * R**r
        * (-R - E) ** (n - r)
        for r in range(n + 1)
    )


def logN(n, m, E, B):
    acc = m * diag(n, E)
    if m == 1:
        return acc
    for a in range(n // 2 + 1):
        for b, c in product(range(1 if m == 2 else (n - 2 * a) // 2 + 1), repeat=2):
            for d in range(1 if m == 2 else (n - 2 * (a + b + c)) // 3 + 1):
                k = a + b + c + d
                if k == 0:
                    continue
                p = 2 * k + d
                W = (
                    s.Rational(
                        factorial(k - 1) * 2**d, prod(map(factorial, (a, b, c, d)))
                    )
                    * B**p
                )
                acc -= W * sum(
                    H(i, a + b + d, E)
                    * H(j, a + c + d, E)
                    * H(n - p - i - j, b + c + d, E)
                    for i in range(n - p + 1)
                    for j in range(n - p - i + 1)
                )
    return acc


expected = [
    0,
    0,
    D * C + C**2,
    C**3,
    -R * D * C**2 + R * C**3 - D**3 * C + D * C**3,
    R * D**4,
    -(C**3) * (R**3 + D**3 + C**3),
]
for n in range(1, 7):
    val = s.Poly(
        s.expand(
            s.Rational(n, 3)
            * (
                logN(n, 3, D, C)
                + 6 * (logN(n, 2, 0, C + D) - logN(n, 2, D, C))
                + 12 * (logN(n, 1, -D, 0) + logN(n, 1, D, 0) - 2 * logN(n, 1, 0, 0))
            )
        ),
        R,
        D,
        C,
    )
    red = s.Poly(val.as_expr(), R, D, C, modulus=3)
    print(n, red.as_expr())
    if n == 5:
        red = s.Poly(red.as_expr().subs(C, 0), R, D, C, modulus=3)
    assert red == s.Poly(expected[n], R, D, C, modulus=3)
for n in (1, 4):
    v = s.Rational((-1) ** (n + 1) * comb(2 * n - 2, n - 1), n)
    e = s.Symbol("e")
    f = v * (
        D**n
        + 4 * ((D - e) ** n - D**n)
        + 4 * ((D - 2 * e) ** n - 2 * (D - e) ** n + D**n)
    )
    if n == 1:
        assert f == D - 4 * e
    else:
        assert s.expand(f.subs(D, e)) == -25 * e**4
    print(2 * n - 1, f, s.expand(f.subs(D, e)))
for n in (2, 6):
    cs = [
        s.Rational(comb(2 * j - 2, j - 1) ** 2, j) * comb(2 * j, 4 * j - 2 * n)
        for j in range((n + 1) // 2, n + 1)
    ]
    assert cs == ([1, 2] if n == 2 else [12, 7000, 44100, 10584])
    print(2 * n - 2, cs, [x % 3 for x in cs])
