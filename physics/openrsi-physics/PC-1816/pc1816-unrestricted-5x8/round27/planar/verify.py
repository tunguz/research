"""Exact algebra for the planar criterion and the coherence cutoffs."""
from fractions import Fraction as Q
from itertools import product


def require(test, description):
    if not test:
        raise ArithmeticError(description)


def check_identities():
    # After clearing z, both sides have degree <=3 in z and <=2 in P.
    for z, p in product(range(4), range(3)):
        lhs = z*(2*z+1-4*p)**2 - (4*p-z)*(4*p*z-1)
        require(lhs == 4*(z+1)*(z*z-3*p*z+p), "two-arc polynomial")
    # The two convex quadratic upper bounds used on the opposing pairs
    # differ by the indicated nonnegative square.
    for x, y, b, q in product(range(3), range(2), range(3), range(1, 4)):
        f = (x-b)*(x*x-b)-x*y*b
        mixed = 4*q*(x-b)*(x*x-b)-x*y*(1+b*q)**2
        require(4*q*f-mixed == x*y*(1-b*q)**2, "opposing-pair square")
    # For equal populations, 16 x^2 F(1/(4x)) is this quintic.
    for x in range(1, 7):
        q = Q(1, 4*x)
        f = (x-q)*(x*x-q)-x*x*q
        require(16*x*x*f == (4*x*x-1)*(4*x**3-1)-4*x**3, "equal-population cutoff")
    for x, sign in [(Q(831838, 10**6), -1), (Q(831839, 10**6), 1)]:
        require(sign*((4*x*x-1)*(4*x**3-1)-4*x**3) > 0, "cutoff bracket")


# Lower x, upper y/x, lower required relative coherence, test-circle radius.
CUTS = [
    (Q(5, 6), Q(1), Q(1, 1500), Q(911, 1000)),
    (Q(7, 8), Q(1), Q(1, 50), Q(883, 1000)),
    (Q(9, 10), Q(1), Q(1, 32), Q(866, 1000)),
    (Q(1), Q(1), Q(1, 13), Q(81, 100)),
    (Q(7, 8), Q(3, 4), Q(1, 12), Q(5, 6)),
    (Q(13, 20), Q(1, 2), Q(1, 24), Q(961, 1000)),
    (Q(3, 5), Q(1, 2), Q(1, 60), Q(1021, 1000)),
]


def check_cut(x, ratio, epsilon, radius):
    b = 1/(4*radius**2)
    require(2*radius**2 >= 1 and 0 < b < min(1, x, x*x), "arc or trace domain")
    require((x-b)*(1-b/(x*x)) > ratio*b, "small-slope witness")
    require(1-2*radius*epsilon*(1+1/x) > 0, "large-slope trace signs")
    require((1-2*radius*epsilon)*(x-2*radius*epsilon*(x+1)) > ratio*radius**2,
            "large-slope witness")


if __name__ == "__main__":
    check_identities()
    for cut in CUTS:
        check_cut(*cut)
    print(f"PASS sharp planar trace criterion identities, equal-population threshold and "
          f"{len(CUTS)} quantitative coherence cutoffs.")
