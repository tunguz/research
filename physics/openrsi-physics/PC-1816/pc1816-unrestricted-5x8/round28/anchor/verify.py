"""Exact verification of the azimuth-independent coherence bounds."""
from fractions import Fraction as Q
from itertools import product


def require(value, name):
    if not value:
        raise ArithmeticError(name)


def inner_trace(a, b):
    return sum(a[i][j] * b[j][i] for i in range(2) for j in range(2))


def multiply(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)]
            for i in range(2)]


def check_formulas():
    # Rephase c to be real. Re and Im of the off diagonal of H enter
    # the trace only through its real part, and its determinant through |z|².
    for x, c, b, z in product(range(4), range(4), range(3), range(3)):
        C = [[x, c], [c, 1]]
        H = [[-b, z], [z, b]]
        tr = inner_trace(C, H)
        require(tr == (1-x)*b+2*c*z, 'traceless trace')
        require(inner_trace(multiply(C, C), H) == (x+1)*tr, 'squared block')
    # For the clean plane C=diag(y,1) with omitted column (0,c),
    # d*HCHd=c²(y|z|²+b²); the squared imaginary part is additive.
    for x, y, c, b, z in product(range(3), range(4), range(3), range(3), range(3)):
        C = [[y, 0], [0, 1]]
        H = [[-1, z], [z, b]]
        hch = multiply(multiply(H, C), H)
        actual = (inner_trace(C, H)*inner_trace(multiply(C, C), H)
                  + c*c*hch[1][1] - x*y*(b+z*z))
        formula = (y-b)*(y*y-b)-x*y*b+c*c*b*b-y*(x-c*c)*z*z
        require(actual == formula, 'clean plane identity')
    # Cleared polynomial used to compare the phase-arc lengths.
    for t, p in product(range(4), range(3)):
        a = t*(2*t+1-4*p)**2-(4*p-t)*(4*p*t-1)
        require(a == 4*(t+1)*(t*t-3*p*t+p), 'two slopes')


def check_population_cover(n=512):
    lower = Q(101, 1000)
    k = 4*lower/(1-lower)
    a = (1-lower)/(4*k*k)
    # y>=k(1+x), so P=y²/[x(1-tau)] >= 4k²/(1-lower).
    require(4*k*k/(1-lower) > Q(1, 2), 'large-slope radius')
    smallest = None
    for i in range(n):
        lo, hi = Q(i, n), Q(i+1, n)
        zhi = 1-lo
        trace_sign = 1-(a/k)*hi*zhi**2
        second_sign = k*k-a*hi*zhi**3
        margin = trace_sign*second_sign-a*hi**2*zhi**2
        require(min(trace_sign, second_sign, margin) > 0, 'small-slope cover')
        smallest = margin if smallest is None else min(smallest, margin)
    return smallest


def check_rational_enclosure():
    # t=2^(2/3), t³=4. Compare t/(12-3t) to 11/50.
    require(Q(132, 83)**3 > 4, 'unrestricted coherence cap')
    lo, hi = Q(21931, 100000), Q(21933, 100000)
    require((12*lo/(1+3*lo))**3 < 4 < (12*hi/(1+3*hi))**3,
            'decimal enclosure')


if __name__ == '__main__':
    check_formulas()
    check_rational_enclosure()
    slack = check_population_cover()
    require(slack > Q(1, 1000), 'minimum checked scaled margin')
    print('PASS traceless and clean-plane identities, universal squared coherence cap'
          ' < 11/50, and the repeated-eigenray cap < 101/1000 on 512 closed cells.')
