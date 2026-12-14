"""Uniform Legendre bounds for even n=12,...,198 (l=n+3 odd).

The finite sums use the exact central binomial coefficients. Positive
summands are rounded *up* individually to integer multiples of 2^-96.
All assertions, including the infinite tails, use rational arithmetic.
No external packages are needed.

Notation follows EFFECTIVE_EVEN.md. Here h_j is the coefficient in the
P_j basis, whose squared mean norm is 1/(2j+1). With lambda=l(l+1),
mu=j(j+1), a=binom(j,j/2)/2^j for even j>=2, we have

    |h_j| = 2(2j+1)a^2 / ((j-1)(j+2)),
    ht_j = lambda h_j / (lambda-mu).

For the first two sums use |P_j|<=1 and sqrt(A)|P_j'|<=sqrt(mu)<j+1/2.
The third sum uses orthogonality of sqrt(A) P_j'. The last two are
squared pointwise Cauchy-Schwarz bounds in the orthonormal basis
sqrt(2j+1) P_j, divided by the squared input L^2 norm. The inverse
for rho2 acts on B0 directly by 1/((lambda-mu)(mu-nu)), so its squared
sum is maximized at the stated upper bound on nu (2.5, 2.25 or 2.14).

For the tails j>N, N even and N>=2l, use lambda/mu<=1/4,
|h_j|<=3/j^2, |ht_j|<=6l^2/j^4, mu/(2j+1)<=j, mu-nu>=j^2,
mu-lambda>=3j^2/4. Thus individual terms are bounded by

    4/j^2, 8l^2/j^3, 36l^4/j^7, 6/j^3, 6/j^7

in the order below. The sum over even j>N of j^(-p) is at most
1/(2(p-1)N^(p-1)) by integration.

Let phi=sqrt(A) ht', E=mean phi^2 and X=mean phi^2/F. Cauchy-Schwarz
applied to mean phi^2 (1-F)/F gives X<=E+sqrt(eta) sup|phi| sqrt(X),
where mean (F-1)^2/F <= eta=(5/2)b^2 sigma^2 <= (5/2)b^2/(1-b).
Test the larger root of this quadratic in sqrt(X) by rational bisection.

The first sum bounds the coefficient l^1 error. For x in [0,1],
|integral_0^x P_j|=A |P_j'(x)|/mu <= x A/2 for j even and >=2.
Indeed for j>2 the even polynomial z=P_j'/x obeys
    A z'' + (2/x-6x)z' + (mu-6)z = 0.
Thus the derivative of z^2+A (z')^2/(mu-6) is
(10x-4/x)(z')^2/(mu-6), so the maximum is at an endpoint.
At x=0, z'=0 and |z|=mu |P_j(0)|<=mu/2. At x=1, z=mu/2.
The case j=2 follows directly. As integral_0^x h >= (4/pi-1)x A,
any coefficient error below 2(4/pi-1) preserves nonnegativity.
"""

from fractions import Fraction as F
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions to check the estimates.")

N = 1024
SCALE = 1 << 96
DEGREES = range(15, 202, 2)
assert N % 2 == 0 and N >= 2 * max(DEGREES)


def up(numerator, denominator):
    """An integer upper bound in units of 1/SCALE."""
    assert numerator >= 0 and denominator > 0
    return (numerator * SCALE + denominator - 1) // denominator


def coefficients():
    for j in range(2, N + 1, 2):
        num = 2 * (2 * j + 1) * comb(j, j // 2) ** 2
        den = (1 << (2 * j)) * (j - 1) * (j + 2)
        assert num * j * j <= 3 * den
        yield j, j * (j + 1), num, den


COEFFS = tuple(coefficients())


def bounds(l, nu=F(5, 2)):
    """Return upper bounds, with the last two already scaled and squared."""
    assert l in DEGREES and nu <= F(5, 2)
    lam = l * (l + 1)
    assert 4 * lam <= (N + 2) * (N + 3)
    error = derivative = energy = inverse = double = 0
    for j, mu, num, den in COEFFS:
        gap = abs(lam - mu)
        htn, htd = num * lam, den * gap
        error += up(num * mu, htd)
        derivative += up(htn * (2 * j + 1), 2 * htd)
        energy += up(mu * htn**2, (2 * j + 1) * htd**2)
        inverse += up(2 * j + 1, gap**2)
        double += up(
            (2 * j + 1) * nu.denominator**2,
            gap**2 * (mu * nu.denominator - nu.numerator) ** 2,
        )

    return (
        F(error, SCALE) + F(2, N),
        F(derivative, SCALE) + F(2 * l**2, N**2),
        F(energy, SCALE) + F(3 * l**4, N**6),
        l * (F(inverse, SCALE) + F(3, 2 * N**2)),
        l**4 * (F(double, SCALE) + F(1, 2 * N**6)),
    )


def with_weight(l, nu=F(5, 2)):
    row = bounds(l, nu)
    assert row[0] < 2 * (4 / F(22, 7) - 1)
    b = F(10, 3 * l * (l + 1) - 8)
    eta = F(5, 2) * b**2 / (1 - b)
    low, high = F(0), F(2)

    def above_root(value):
        return value > row[2] and (value - row[2]) ** 2 > eta * row[1] ** 2 * value

    assert above_root(high)
    for _ in range(40):
        mid = (low + high) / 2
        if above_root(mid):
            high = mid
        else:
            low = mid
    return row + (high,)


def report(results, start, limits):
    degrees = range(start, DEGREES[-1] + 1, 2)
    print(f"Checking {len(degrees)} odd degrees {start} to {degrees[-1]}.")
    names = (
        "sum |h_j-ht_j|",
        "sup sqrt(A)|ht'|",
        "mean A ht'^2",
        "sqrt(l) sup |rho| / P*",
        "l^2 sup |rho2| / P*",
        "mean A ht'^2/F",
    )
    for i, (label, limit) in enumerate(zip(names, limits)):
        largest, degree = max((results[l][i], l) for l in degrees)
        assert largest < (limit if i not in (3, 4) else limit**2), (
            label,
            degree,
            largest,
        )
        # Print a decimal upper bound, also rounded upwards.
        precision = 10**7
        if i not in (3, 4):
            rounded = -(-largest.numerator * precision // largest.denominator)
        else:
            rounded = 1 + isqrt(largest.numerator * precision**2 // largest.denominator)
        print(
            f"PASS {label} <= {rounded // precision}.{rounded % precision:07d}"
            f" (largest bound at l={degree})"
        )


def main():
    print("Bounds for nu <= 2.5")
    results = {l: with_weight(l) for l in DEGREES}
    report(results, 15, map(F, ("0.389", "14.362", "0.715", "1.11", "0.72", "0.88")))
    print("Bounds for nu <= 2.25")
    results = {l: with_weight(l, F("2.25")) for l in DEGREES if l >= 25}
    report(results, 25, map(F, ("0.261", "14.362", "0.638", "1.11", "0.655", "0.700")))
    print("Bounds for nu <= 2.14")
    results = {l: with_weight(l, F("2.14")) for l in DEGREES if l >= 35}
    report(results, 35, map(F, ("0.200", "14.362", "0.608", "1.11", "0.633", "0.641")))
    report(results, 39, map(F, ("0.183", "14.362", "0.600", "1.11", "0.631", "0.628")))
    report(results, 59, map(F, ("0.131", "14.362", "0.579", "1.11", "0.626", "0.592")))


if __name__ == "__main__":
    main()
