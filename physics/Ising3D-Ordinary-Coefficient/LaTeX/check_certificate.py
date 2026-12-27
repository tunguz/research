#!/usr/bin/env python3
"""Exact checks for the ordinary-coefficient paper. Run with Python 3.9+.

Only the standard library is used. Section 5 uses integer and rational
arithmetic, including enclosure of the elementary functions.
The examples in Section 2 and Appendix B are checked separately.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt

A, B = Q("4.2"), Q(".275")
R, F = Q(".17"), Q(".235")
D0, D1, D3 = Q(".11"), Q("3.75"), Q(".8375")
ETA, ARC = Q(".99"), Q(".1235")
# b = tan(v/2), upper height, split, upper end, tangent for the next segment
NODES = tuple(tuple(map(Q, row.split())) for row in (
    "0    0      0    0    0",
    ".2   .5525 .883 .930 .28",
    ".35  .987  .885 .973 .42",
    ".5  1.457  .910 1    .56",
    ".65 1.987  1    1    .68",
    ".8  2.610  1    1    .80",
    "1   3.310  0    0    0",
))
MINIMA = (
    (59141, 2224, 7, 7, 111),
    (119265, 6589, 108, 108, 1138),
    (195090, 14480, 588, 354, 2227),
    (261277, 18772, 585, 585),
    (219,),
)
MARGINS = ((0, 2), (40, 90), (59, 41), (66, 37), (312, 278), (1447, 5469))


def require(condition, where):
    if not condition:
        raise ArithmeticError(where)


class Poly:
    """Dense rational polynomials in one variable, low degree first."""
    def __init__(self, coeffs):
        self.c = [Q(x) for x in coeffs]
        while len(self.c) > 1 and not self.c[-1]:
            self.c.pop()

    @staticmethod
    def lift(x):
        return x if isinstance(x, Poly) else Poly([x])

    def __add__(self, other):
        b = self.lift(other).c
        result = [Q(0)] * max(len(self.c), len(b))
        for row in (self.c, b):
            for i, x in enumerate(row):
                result[i] += x
        return Poly(result)

    __radd__ = __add__

    def __neg__(self):
        return Poly(-x for x in self.c)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = self.lift(other).c
        result = [Q(0)] * (len(self.c) + len(b) - 1)
        for i, x in enumerate(self.c):
            for j, y in enumerate(b):
                result[i + j] += x*y
        return Poly(result)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (Q(1) / scalar)

    def __pow__(self, exponent):
        require(isinstance(exponent, int) and exponent >= 0, "polynomial power")
        result = Poly([1])
        for _ in range(exponent):
            result *= self
        return result

    def __call__(self, x):
        result = Q(0)
        for v in reversed(self.c):
            result = result*x + v
        return result


def transform(poly, degree, c, d):
    """Apply the double binomial sum of the paper on the interval [c,d]."""
    require(len(poly.c) <= degree + 1 and c < d, "degree or interval")
    q = [Q(0)] * (degree+1)
    for ell, p in enumerate(poly.c):
        for j in range(ell+1):
            a = p*comb(ell, j)*c**(ell-j)*d**j
            for k in range(degree-ell+1):
                q[j+k] += a*comb(degree-ell, k)
    require(q[0] == poly(c) and q[-1] == poly(d), "endpoint coefficients")
    require(sum(q) == 2**degree * poly((c+d)/2), "midpoint value")
    return q


def sqrt_bounds(x):
    """Enclose a square root by adjacent multiples of 10^-12."""
    scale = 10**12
    k = isqrt((x.numerator * scale**2) // x.denominator)
    lo, hi = Q(k, scale), Q(k+1, scale)
    require(lo**2 <= x < hi**2, "square root")
    return lo, hi


def angle(x):
    """Rational interval enclosing 2 atan(x)."""
    if x == 1:
        a, b = angle(Q(1, 5))
        c, d = angle(Q(1, 239))
        return 4*a-d, 4*b-c  # Machin's identity
    require(0 <= x <= Q('.8'), "arctangent range")
    s = sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(48))
    return 2*s, 2*(s + x**97/97)


def atanh_sqrt(x, n=48):
    """Enclose atanh(sqrt(x)) using the positive series and its tail."""
    require(0 <= x < 1, "atanh range")
    if x == 0:
        return Q(0), Q(0)
    lo, hi = sqrt_bounds(x)
    s = sum(x**k/(2*k+1) for k in range(n))
    return lo*s, hi*(s + x**n/((2*n+1)*(1-x)))


def inner():
    q, delta = Q('.563'), Q('.026')
    t2 = R/(1-delta)**2
    d, p = 1+q+q*q, 1-q**3
    z = (1-delta)*p
    small = sum((6*p)**j * trees * t2**m for j, (trees, m) in enumerate(
        zip((1, 1, 2, 5, 14), (3, 5, 7, 8, 10))))
    require(t2**2 * d < q**4, "geometric decay")
    require(z*(small+d**4*(t2/q**2)**11) < Q('.0252') < delta, "deletion")
    require(z * sum(F**k/factorial(k) for k in range(5)) > 1, "inner height")
    lo, hi = sqrt_bounds(R)
    pi_lo, pi_hi = (2*v for v in angle(Q(1)))
    require(4*F*lo*(1-R/3)/pi_hi > D0, "outer arc correction")
    require(4*F*hi/pi_lo < ARC, "arc upper bound")
    require((3*A+5*B)/8 < Q(9, 5), "series tail coefficient")
    require(A-B-D0-D1 > Q(9, 5)*R**2/(1-R), "inner series tail")
    require(D3 == A/6+B/2, "cubic cancellation")


def outer():
    s = Poly([0, 1])
    m = A-B*(8*s*s + 4*s - 1)
    poly = (25+144*s*s)*m**4 - (100*(1+s)-13*s*m*m)**2
    coeff = transform(poly, 10, Q(0), Q(1))
    signs = "".join("+" if x > 0 else "-" if x < 0 else "0" for x in coeff)
    require(signs == "+++++++----", "outer derivative")
    require((A+B)**2 > 20 and 0 < A-11*B and 26*(A-11*B)**2 < 200,
            "outer endpoint derivatives")
    top = atanh_sqrt(Q(25, 26), 256)[1] + 5*atanh_sqrt(Q(1, 26))[1]
    lower = A*atanh_sqrt(Q(1, 2))[0] - B*sqrt_bounds(Q(2))[1]
    require(top < NODES[-1][1] < lower, "outer endpoint heights")
    print("Outer derivative signs, low degree first:", signs)


def line(b, height, split, end):
    """Form both cleared polynomials, then check every transformed coefficient."""
    z = Poly([0, 1])
    r = 1-(1-b*b)*z**2
    a, t = b*z**2, b*b*z**2
    require(height > F and 0 < split <= end <= 1, "line data")
    require(r(split) > R and r(end) > 0, "positive denominators")
    require(end == 1 or r(end) <= R, "coverage")
    first = b*z*(A*(1-t/6+3*t**2/40) - B*(2*z**2-1)*(1+t/2) + B*t**2/8)
    # These are r^3 times g_1 and g_3 in the upper bound.
    rg1 = R*r**2*(1-r)/(1-R)
    rg3 = R**3*(1-r**3)/(1-R**3)
    gap = (height-first+D0*a)*r**3 + a*(D1*rg1+D3*rg3*(3*r-4*a**2))
    first_test = gap*(r-R) - ARC*a*r**3
    second_test = gap - F*r**3
    cuts = (Q(0), split/2, 3*split/4, 7*split/8, split) if b < Q('.8') else (Q(0), split)
    rows = [transform(first_test, 14, c, d) for c, d in zip(cuts, cuts[1:])]
    if split < end:
        rows.append(transform(second_test, 12, split, end))
    if b == Q('.20'):
        q = rows[2]
        require(min(q) == q[14] == first_test(7*split/8), "worked minimum")
        require(Q('7.58') < q[14]*10**6 < Q('7.59'), "worked bracket")
    require(all(min(row) > 0 for row in rows), ("polynomial signs", b))
    return tuple((10**6*min(row))//1 for row in rows), sum(map(len, rows))


def supports():
    """Enclose both endpoints of every tangent comparison."""
    results, positive = [], []
    for (b, h, _, _, p), (c, k, *_) in zip(NODES, NODES[1:]):
        base = atanh_sqrt(2*p*p/(1+p*p))
        slope = [v/(1-p*p) for v in sqrt_bounds(2*(1+p*p))]
        u, v = angle(p)
        scaled = []
        for t, height in ((b, h), (c, k)):
            x, y = angle(t)
            delta = (x-v, y-u) if t != p else (Q(0), Q(0))
            products = [m*dv for m in slope for dv in delta]
            lo = ETA*(2*base[0]+min(products))-height
            hi = ETA*(2*base[1]+max(products))-height
            if t == p == 0:
                require(lo == hi == 0, "zero endpoint")
            else:
                require(0 < lo <= hi, ("supporting line", p, t))
                positive.append((lo, hi))
            require((10**4*lo)//1 == (10**4*hi)//1, "ambiguous printed floor")
            scaled.append((10**4*lo)//1)
        results.append(tuple(scaled))
    require(len(positive) == 11, "strict comparisons")
    require(Q('.0002357') < min(lo for lo, hi in positive) and
            min(hi for lo, hi in positive) < Q('.0002358'), "least margin")
    require(tuple(results) == MARGINS, "printed tangent margins")
    print("Scaled tangent margins:", *results)


def certificate():
    require(NODES[0][:2] == (0, 0) and NODES[-1][0] == 1, "strip endpoints")
    require(all(a[0] < b[0] for a, b in zip(NODES, NODES[1:])), "ordered lines")
    require(0 < ETA < 1, "strict margin")
    b = Q('1.001')
    require(ETA*b**3/Q('.999') < Q('.994'), "frequency interpolation")
    inner()
    outer()
    checks = [line(*node[:4]) for node in NODES[1:-1]]
    minima = tuple(v for v, count in checks)
    require(minima == MINIMA, "printed polynomial minima")
    require(sum(map(len, minima)) == 20, "number of intervals")
    require(sum(count for v, count in checks) == 294, "number of coefficients")
    print("Scaled minima on 20 intervals (294 positive coefficients):")
    for row in minima:
        print("  ", *row)
    supports()


def mixed_coefficient(r, s, j):
    """Coefficient of u^j in (u(2+u))^r (1+u)^s."""
    return sum(comb(r, i)*2**(r-i)*comb(s, j-r-i)
               for i in range(max(0, j-r-s), min(r, j-r)+1))


def examples():
    # The first two activity coefficients are Y^3 and 6Y^5 - 7Y^6.
    y = Poly([0, 1])
    a = (3, 6, 9, 8, 7)
    require(((1-y)**2 * Poly(a)).c == (3-4*y**3-6*y**5+7*y**6).c, "P2")
    x, n, j = Q(1, 3), 2, 5
    require((1-Q(j+1, 12))**2 < x <= (1-Q(j, 12))**2, "rank j")
    d = [comb(n+k-1, k) for k in range(5)]
    entries = [Q(a[k], 3*d[k]) for k in range(5)]
    nb = [d[k]*(1-x)**n*x**k for k in range(5)]
    marks = [d[k]*mixed_coefficient(n, 4*n-2*k, j) for k in range(5)]
    require(entries == [1, 1, 1, Q(2, 3), Q(7, 15)], "normalized entries")
    require([729*t for t in nb] == [324, 216, 108, 48, 20], "unconditional")
    require(1-sum(nb) == Q(13, 729), "unconditional tail")
    require(marks == [344, 292, 132, 24, 0], "marked counts")
    require(sum(marks) == comb(12, j) == 792, "conditional total")
    require(sum(t*b for t, b in zip(nb, entries)) == Q(2068, 2187), "moment")
    require(sum(t*b for t, b in zip(marks, entries))/792 == Q(98, 99), "rank")
    require(entries[(n*x)//(1-x)] == 1, "ordinary coefficient")
    print("Order 2: evaluated row 2068/2187, Bernstein rank 98/99, ordinary entry 1.")

    n, m = 64, 16
    c = comb(2*n, n)//2
    d = [comb(n+k-1, k) for k in range(2*n+1)]
    v = [min(c, c*(2*n+1-k)//(2*n-1)) for k in range(2*n+1)]
    amp = c*d[2*m]//(10*comb(n, m))
    require((n+m-1)*d[m-1]*(v[m-1]-v[m]) > m*amp, "derivative absorption")
    require(all(v[k]*d[k] + amp*(-1)**(k-m)*comb(n, k-m) > 0
                for k in range(m, n+m+1)), "positive perturbed coefficients")
    delta = Q(amp*comb(n, m), c*d[2*m])
    require(Q('.099') < delta <= Q('.1'), "ordinary change")
    changes = [Q(amp*mixed_coefficient(2*n, 2*n-2*m, j), c*comb(6*n, j))
               for j in range(6*n+1)]
    require(max(changes) == changes[256] < Q(8, 10**13), "Bernstein change")
    print("Order 64: ordinary change > 0.099, maximum rank change < 8e-13 at j=256.")


def figure():
    """Recompute Figure 1 and, when present, compare main.tex point by point."""
    import re
    from pathlib import Path

    x, n, j = Q(1, 3), 64, 162
    require((1-Q(j+1, 6*n))**2 < x <= (1-Q(j, 6*n))**2, "figure rank")
    require(n*x/(1-x) == 32, "figure column")
    cumul_a = cumul_b = Q(0)
    expected = []
    for k in range(52):
        d = comb(n+k-1, k)
        a = d*(1-x)**n*x**k
        b = Q(d*mixed_coefficient(n, 4*n-2*k, j), comb(6*n, j))
        if k == 32:
            require((round(10000*a), round(10000*b)) == (574, 721),
                    "legend percentages")
        cumul_a += a
        cumul_b += b
        if k >= 11:
            # Distances in thousandths of one TeX point for a 116 pt axis.
            expected.append((k, round(116000*cumul_a), round(116000*cumul_b)))
    source = Path(__file__).with_name("main.tex")
    if source.exists():
        tex = source.read_text(encoding='utf-8')
        match = re.search(r"\\def\\prevA\{([\d.]+)\}\\def\\prevB\{([\d.]+)\}", tex)
        require(match is not None, "figure initial values")
        rows = [("11", *match.groups())]
        rows.extend(re.findall(r"\\cdfrow\{(\d+)\}\{([\d.]+)\}\{([\d.]+)\}", tex))
        actual = [(int(k), 1000*Q(a), 1000*Q(b)) for k, a, b in rows]
        require(actual == expected, "Figure 1 coordinates")
        print("Figure 1: both sets of 41 plotted ordinates agree with main.tex.")
    else:
        print("Figure 1: legend checked. Place main.tex alongside to check coordinates.")



def finite_prescription():
    """Build the first three rows directly from the marked torus quotient."""
    from itertools import product, combinations

    def adjacent(x, y, side):
        return sum(min(abs(a-b), side-abs(a-b)) for a, b in zip(x, y)) == 1

    y = Poly([0, 1])
    # Reference rows from Li, Li, Qi and Sun, Eq. (A.21).
    targets = ([1, 1, 1], [3, 6, 9, 8, 7], [10, 30, 60, 85, 105, 84, 64])
    for n, expected in enumerate(targets, start=1):
        side = 2*n+1
        sites = list(product(range(side), repeat=3))
        full, marked = [Poly([1])], [Poly([0])]
        # Mark the origin. Each j-set occurs j times among all possible marks.
        for j in range(1, n+1):
            counts = [0]*(3*j+1)
            for rest in combinations(sites[1:], j-1):
                pairs = combinations((sites[0],)+rest, 2)
                edges = sum(adjacent(x, z, side) for x, z in pairs)
                counts[3*j-edges] += 1
            marked.append(Poly(counts))
            full.append(marked[j] * len(sites) / j)
            require(full[j](1) == comb(len(sites), j), "torus subset count")
        # Divide (1+z)^(2n) Q^o by Q, retaining only z-degrees through n.
        series = [Poly([0])]
        for i in range(1, n+1):
            total = sum((comb(2*n, i-j)*marked[j] - full[j]*series[i-j]
                         for j in range(1, i+1)), Poly([0]))
            series.append(total)
        numerator = comb(2*n, n)//2 - series[n]
        require(numerator.c == (Poly(expected)*(1-y)**n).c, ("torus row", n))
    print("Marked torus prescription: orders 1, 2 and 3 reproduced.")



if __name__ == "__main__":
    certificate()
    finite_prescription()
    examples()
    figure()
    print("All exact checks passed.")

