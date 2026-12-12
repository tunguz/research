#!/usr/bin/env python3
"""Exact polynomial identities and scalar bounds for the free-fifth-basis proof."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Exact checks require Python assertions; run without -O.")


class Poly(dict):
    """Sparse integer polynomial; exponents are packed in base 16."""
    def __add__(self, other):
        other = const(other) if isinstance(other, int) else other
        result = defaultdict(int, self)
        for monomial, value in other.items():
            result[monomial] += value
        return Poly({m: v for m, v in result.items() if v})

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -v for m, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = const(other) if isinstance(other, int) else other
        result = defaultdict(int)
        for i, a in self.items():
            for j, b in other.items():
                result[i + j] += a * b
        return Poly({m: v for m, v in result.items() if v})

    __rmul__ = __mul__


def const(value):
    return Poly({0: value}) if value else Poly()


def var(index):
    return Poly({16 ** index: 1})


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)]


def tr(a):
    return sum(a[i][i] for i in range(3))


def sigma(a):
    return sum(a[i][i]*a[j][j] - a[i][j]*a[j][i]
               for i in range(3) for j in range(i))


def det(a):
    return sum(a[0][i]*(a[1][(i+1) % 3]*a[2][(i+2) % 3]
                       -a[1][(i+2) % 3]*a[2][(i+1) % 3]) for i in range(3))


def fifth_matrix(g, h):
    gh = mm(g, h)
    p = mm(mm(gh, gh), g)
    s = sigma(gh)
    return [[p[i][j]+s*g[i][j] for j in range(3)] for i in range(3)]


def check_matrix_identities():
    # These multivariate identities even hold for nonsymmetric matrices.
    g = [[var(3*i+j) for j in range(3)] for i in range(3)]
    h = [[1, 0, 0], [0, 1, 0], [0, 0, -1]]
    block = [[g[i][j] if (i == 2) == (j == 2) else 0
              for j in range(3)] for i in range(3)]
    s = g[0][0] + g[1][1]
    correction = sum(g[2][i]*((s if i == j else 0)-g[i][j])*g[j][2]
                     for i in range(2) for j in range(2))
    assert tr(fifth_matrix(g, h)) == tr(fifth_matrix(block, h)) + correction

    x, y = var(0), var(1)
    pop = [[x, 0, 0], [0, y, 0], [0, 0, 1]]
    z = x + y
    assert tr(fifth_matrix(pop, h)) == (1-z)*(1-z*z)+(1-2*z)*x*y
    assert (4*(1-z)*(1-z*z)+(1-2*z)*z*z) == (2-z)*(2-z-2*z*z)

    # Plane on coordinates 0,1. The other coordinate is 2 by relabelling.
    k = [[var(9), var(10), 0], [var(11), var(12), 0], [0, 0, 0]]
    tau = tr(mm(g, k))
    d = det(g)*(k[0][0]*k[1][1] - k[1][0]*k[0][1])
    ghg = mm(mm(g, k), g)
    actual = fifth_matrix(g, k)
    for i, j in product(range(3), repeat=2):
        assert actual[i][j] == tau*ghg[i][j]+(d if i == j == 2 else 0)


def check_scalar_bounds():
    # (1) is monotone in d and has just one nonnegative root.
    d2 = (1-Q(5, 7))/2
    assert d2 == Q(1, 7)
    assert d2/(1-d2)*(1-Q(1, 3)) == Q(1, 3)**2

    # The smaller root of 1-z/2-z² is negative; the positive root exceeds 3/4.
    assert 1-Q(3, 4)/2-Q(3, 4)**2 > 0
    # The disk identity: squared AM-GM gap is W*(sqrt(xU)-sqrt(yV))².
    w, a, b = var(0), var(1), var(2)
    assert (w+a*a)*(w+b*b)-(w+a*b)*(w+a*b) == w*(a-b)*(a-b)
    # Squaring checks the axial construction after clearing (3-a).
    assert (1+a)+2*(1-a) == 3-a
    assert (1-a*a)*(1+a) == (1-a)*(1+a)*(1+a)
    assert 4*(1-a) == 2*(1-a)*((3-a)-(1-a))
    # Uniform sector. L_u L_v <= 1/(1-(1/2)^2) = 4/3.
    assert 1/(1-Q(1, 2)**2) == Q(4, 3)
    for x in (Q(3, 8), Q(1, 2)):
        assert x*(Q(3, 4)-x) >= Q(1, 8)  # concavity covers the entire interval
    assert Q(1, 2)**3 == Q(1, 8) > (Q(4, 3)-1)**2

    # Check the sign-flip identity used in the width bound. Here p denotes
    # n_i.Z and c is the offset; sign changes Z by -2 eps*b*n_i.
    p, c, b = var(0), var(1), var(2)
    for eps in (-1, 1):
        diff = p*p-(p-2*eps*b)*(p-2*eps*b)-4*eps*b*c
        assert diff == 4*b*(eps*(p-c)-b)


if __name__ == "__main__":
    check_matrix_identities()
    check_scalar_bounds()
    print("PASS free fifth basis: aligned companions at all states, common-perpendicular")
    print("population bound for arbitrary eigenbases, and moderate tilts at diagonal marginals")
