"""Order-7 diagonal kernel estimates for SEVEN_BOUND.md, using exact rationals."""

from fractions import Fraction as Q
from math import comb, isqrt, lcm

from odd_extend_bounds import basis, moments, root

if not __debug__:
    raise RuntimeError("Enable assertions.")


def polynomial(ell):
    """B and C are polynomials in X plus opposite multiples of sqrt(1-X²)."""
    p, c = basis.diagonal(ell)
    n = 2 * ell
    # Transform the Jacobi density from (1-X)/2 to X.
    diag = [
        sum((-1) ** i * c * p[k] * comb(k, i) / 2**k for k in range(i, n + 1))
        for i in range(n + 1)
    ]
    assert not any(diag[1::2])
    assert sum(diag[i] / (i + 1) for i in range(0, n + 1, 2)) == 1
    poly, radical = moments.expand(ell)
    # Convert conventional Legendre coefficients to monomials.
    bp = [
        sum(
            poly[k]
            * (-1) ** ((k - i) // 2)
            * comb(k, (k - i) // 2)
            * comb(k + i, k)
            / 2**k
            for k in range(i, n + 1, 2)
        )
        for i in range(n + 1)
    ]
    cp = [Q(35, 12) * v - b for v, b in zip(diag, bp)]
    assert not any(bp[1::2]) and not any(cp[1::2])
    assert sum(bp) == sum(cp) == 0 and radical > 0
    return bp, cp, radical


def coeffs(p, n, m):
    """Exact Bernstein numerators and common denominator on [(m-1)/n,m/n]."""
    d = len(p) - 1
    scale = lcm(*(v.denominator for v in p))
    binom = lcm(*(comb(d, j) for j in range(d + 1)))
    a = [int(v * scale) * n ** (d - i) for i, v in enumerate(p)]
    x = m - 1
    t = [
        sum(a[k] * comb(k, i) * x ** (k - i) for k in range(i, d + 1))
        * (binom // comb(d, i))
        for i in range(d + 1)
    ]
    bern = [sum(t[j] * comb(i, j) for j in range(i + 1)) for i in range(d + 1)]
    return bern, scale * binom * n**d


def ceil(i, j):
    return -(-i // j)


def kernel_bounds(ell, n):
    bp, cp, radical = polynomial(ell)
    d = 2 * ell
    scale = 10**7
    upper = []
    bm0, bm1 = [moments.expand(ell)[0][0] + radical * pi4 for pi4 in moments.PI4]
    assert -2 < bm0 < bm1 < -1
    for m in range(1, n + 1):
        # Bound sqrt(1-X²) between its chord and tangent at the left.
        la = isqrt((n * n - (m - 1) ** 2) * scale**2) // n
        lb = isqrt((n * n - m * m) * scale**2) // n
        ds = (radical / scale).denominator * d
        numer = (radical / scale).numerator
        lo = [((d - j) * la + j * lb) * numer for j in range(d + 1)]
        end = (la + 1) - ((m - 1) * scale**2 // ((la + 1) * n * n))
        hi = [((d - j) * (la + 1) + j * end) * numer for j in range(d + 1)]
        b, db = coeffs(bp, n, m)
        c, dc = coeffs(cp, n, m)
        small = Q(min(x * ds + y * db for x, y in zip(b, lo)), db * ds) - bm1
        big = Q(max(x * ds + y * db for x, y in zip(b, hi)), db * ds) - bm0
        assert -25 < small <= big < 25
        upper.append(
            max(0, ceil(scale * max(x * ds - y * dc for x, y in zip(c, lo)), dc * ds))
        )

    # Symmetry. Bound the Hilbert-Schmidt integral by an upper sum.
    upper = upper[::-1] + upper
    # Right-endpoint upper bounds for ((1+X)(2-X)/(1-X))².
    # The last cell has no cell to its right and uses no such factor.
    fac = [
        ceil(scale * ((n + i) * (2 * n - i)) ** 2, (n * (n - i)) ** 2)
        for i in range(1 - n, n)
    ] + [0]
    diag = 16 * scale**2 * sum(c * c for c in upper)
    cross = acc = 0
    for a, x, b in zip(fac, upper, reversed(fac)):
        cross += 2 * acc * x * b
        acc += a * x
    hs = root(Q(diag + cross, 36 * scale**4 * (2 * n) ** 2))
    assert hs < Q("1.67")
    return hs


def primitive(ell, n):
    poly, radical = moments.expand(ell)
    lam = ell * (ell + 1)
    assert n >= 2 * ell and n % 2 == 0
    tail = radical * moments.PI4[1] * Q(2, 3 * n**3)
    assert tail < Q(".00027")
    upper = 0
    # Both endpoint polynomials suffice since all coefficients are affine in pi/4.
    for pi4 in moments.PI4:
        p = [Q(0)] * (n // 2)
        antiderivative = [Q(0)] * (n + 2)
        for k in range(2, n + 1, 2):
            if k == ell:
                continue
            mu = k * (k + 1)
            c = ((poly[k] if k < len(poly) else 0) + radical * pi4 * moments.h(k)) / (
                lam - mu
            )
            antiderivative[k + 1] += c / (2 * k + 1)
            antiderivative[k - 1] -= c / (2 * k + 1)
            # The polynomial -primitive/(X (1-X²)) in the variable X².
            for i in range(2, k + 1, 2):
                p[i // 2 - 1] += (
                    c
                    * (-1) ** ((k - i) // 2)
                    * comb(k, (k - i) // 2)
                    * comb(k + i, k)
                    * i
                    / (mu * 2**k)
                )
        upper = max(
            upper,
            root(sum(r * r / (2 * i + 1) for i, r in enumerate(antiderivative))) + tail,
        )
        for j in range(1, 65):
            z, d = coeffs(p, 64, j)
            assert Q(min(z), d) > Q(".005") > 2 * tail
    assert upper < Q(".009")
    return upper


def verify():
    primitive(10, 64)
    print("PASS primitive sign and norm < .009")
    hs = kernel_bounds(10, 256)
    print("PASS negative mean and centered supremum < 25")
    print("PASS upper bound on Hilbert-Schmidt norm", hs)


if __name__ == "__main__":
    verify()
