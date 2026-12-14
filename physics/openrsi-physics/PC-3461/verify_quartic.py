"""Exact quartic moment bounds for the Jacobi basis of EFFECTIVE_EVEN.md.

terms(l) returns (i,j,k,m,c) for i<=j<=k<=m<=l-3 with nonzero integral.
Here c bounds the squared integral times the number of distinct orderings,
rounded UP once after multiplication. Its type is fractions.Fraction.

Write A=1-X^2, n=j+3, R_j=2^n P_n''' with integral coefficients.
The reference basis e_j=sqrt(2/sin(theta)) Y_j is, up to sign,

    e_j = sqrt(w_j) A^(3/2) R_j,
    w_j = (2j+7) j! / ((j+6)! 4^(j+3)).

The sign from X=-cos(theta) drops out after squaring. Products of four
basis functions therefore require only integrals of A^6 times polynomials
with integer coefficients. The uniform mean of A^6 X^(2p) is

    2^6 6! / ((2p+1)(2p+3)...(2p+13)),

by six integrations by parts. Odd powers have zero mean. For speed all
these moments use a common denominator, so the polynomial arithmetic and
all cancellations are exact integers. No floating-point operations occur.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, gcd

SCALE = 10**12


def _polynomial(j):
    """Coefficients of R_j at powers (j mod 2), (j mod 2)+2, ..., j."""
    n = j + 3
    # From Rodrigues' formula for P_n. The derivative is taken three times.
    return tuple(
        (-1) ** r
        * comb(n, r)
        * comb(2 * n - 2 * r, n)
        * (n - 2 * r)
        * (n - 2 * r - 1)
        * (n - 2 * r - 2)
        for r in range(j // 2, -1, -1)
    )


def _multiply(a, b, offset):
    result = [0] * (len(a) + len(b) - 1 + offset)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            result[i + j + offset] += u * v
    return tuple(result)


def _moments(max_p):
    denominators = []
    common = 1
    for p in range(max_p + 1):
        den = 1
        for h in range(7):
            den *= 2 * p + 2 * h + 1
        denominators.append(den)
        common = common // gcd(common, den) * den
    return tuple(64 * factorial(6) * (common // den) for den in denominators), common


def _multiplicity(i, j, k, m):
    """Number of distinct ordered permutations of the sorted quadruple."""
    if i == m:
        return 1
    if i == k or j == m:
        return 4
    if i == j and k == m:
        return 6
    if i == j or j == k or k == m:
        return 12
    return 24


@lru_cache(maxsize=None)
def terms(l):
    """All nonzero squared moments through index l-3, with multiplicity."""
    if not isinstance(l, int) or l < 3:
        raise ValueError("l must be an integer >= 3")
    n = l - 3
    indices = range(n + 1)
    moments, denominator = _moments(2 * n)
    polynomials = [_polynomial(j) for j in indices]
    weights = [
        Fraction((2 * j + 7) * factorial(j), factorial(j + 6) << (2 * j + 6))
        for j in indices
    ]
    pairs = {}
    for i in indices:
        for j in range(i, n + 1):
            # Two odd polynomials contribute an extra factor X^2.
            coefficients = _multiply(polynomials[i], polynomials[j], i & j & 1)
            parity = (i + j) % 2
            # Combine this pair with X^(2p+parity) in the other pair.
            projected = tuple(
                sum(v * moments[p + q + parity] for q, v in enumerate(coefficients))
                for p in range(n + 1 - parity)
            )
            weight = weights[i] * weights[j]
            pairs[i, j] = coefficients, projected, weight.numerator, weight.denominator

    result = []
    for i in indices:
        for j in range(i, n + 1):
            _, projected, a, b = pairs[i, j]
            for k in range(j, n + 1):
                # Odd total index gives an odd integrand.
                for m in range(k + ((i + j) & 1), n + 1, 2):
                    poly, _, u, v = pairs[k, m]
                    integral = sum(x * y for x, y in zip(projected, poly))
                    if integral:
                        num = integral**2 * a * u * _multiplicity(i, j, k, m)
                        den = denominator**2 * b * v
                        rounded = (num * SCALE + den - 1) // den
                        result.append((i, j, k, m, Fraction(rounded, SCALE)))
    return tuple(result)


def _self_test():
    """Independent low-degree check by expanding the full polynomials."""
    from itertools import combinations_with_replacement, permutations

    if not __debug__:
        raise RuntimeError("Enable assertions to run the self-test")
    # Directly derived using P3 through P6. Keep full (even and odd) powers.
    polys = ((120,), (0, 1680), (-1680, 0, 15120), (0, -30240, 0, 110880))
    actual = {idx[:4]: idx[4] for idx in terms(6)}
    for idx in combinations_with_replacement(range(4), 4):
        poly = [
            (-1) ** (p // 2) * comb(6, p // 2) if p % 2 == 0 else 0 for p in range(13)
        ]
        w = Fraction(1)
        for j in idx:
            poly = _multiply(poly, polys[j], 0)
            w *= Fraction((2 * j + 7) * factorial(j), factorial(j + 6) * 4 ** (j + 3))
        mean = sum(Fraction(poly[p], p + 1) for p in range(0, len(poly), 2))
        value = len(set(permutations(idx))) * w * mean**2
        estimate = actual.get(idx, 0)
        assert 0 <= estimate - value < Fraction(1, SCALE), (idx, estimate, value)
    assert terms(3) == terms(6)[:1]
    print("PASS direct polynomial checks for all sorted tuples through index 3.")
    print(f"PASS {len(terms(27))} nonzero quartic terms through index 24.")


if __name__ == "__main__":
    _self_test()
