"""Exact arithmetic checks for the partial response and four-input results."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product


def require(condition):
    if not condition:
        raise AssertionError("failed an exact proof check")


def identities():
    # Multiquadratic identity for the (N,h,c^2) constraint (2).
    # Checking three different values per variable determines the polynomial.
    for n, h, z in product(range(2, 5), range(3), range(3)):
        lhs = h*h + (1-z)*(1-2*h-(n-1)*(h-1))
        require(lhs == h*h - (n+1)*(1-z)*h+n*(1-z))
        require((n+1)**2 - 4*n == (n-1)**2)
    # The three-vector exclusion calculation, degree <=2 per variable.
    for x, y, z in product([0, Q(1, 2), 1], repeat=3):
        a, b, d = (1-x)*y, x*(1-z), (1-y)*z
        u, v = x*y*z, (1-x)*(1-y)*(1-z)
        require(a+b+d == 1-u-v and a*b*d == u*v)
    print("PASS discriminant and three-vector polynomial identities")


def bounds():
    s, r, t = Q(1, 74), Q(3, 10), Q(1, 3)
    lower = 2*(r/3-s)**2/(1+r*r)
    upper = 18*s*s*(1+1/(1-3*s))**2
    require(0 < s < r/3 and lower > upper)
    require(2*(t-s+(t-s)**2)+t > 1)
    # A rational upper bound on sqrt(2/3).
    cap = Q(41, 50)
    require(cap**2 > Q(2, 3) > r*r)
    det = 1 - Q(2, 3) - 2*r*r - 2*cap*r*r
    require(det > 0)
    print("PASS radius", s, "squared norm gap", lower-upper,
          "Gram determinant lower bound", det)


def graph():
    # Each occurrence uses a half-length from 2,5,8,11,... Alice vertices.
    # Seven cycles already need at least fourteen vertices.
    fits = []
    for count in range(3, 7):
        for lengths in combinations_with_replacement(range(2, 13, 3), count):
            if lengths.count(2) > 1 or sum(lengths) > 12:
                continue
            for excess in range(count-2):
                if count >= 3+excess:
                    fits.append((lengths, excess))
    require(fits == [((2, 5, 5), 0)])
    # The ten Bob positions belong to two disjoint five-cycles of positions.
    placements = 0
    for slots in combinations(range(10), 4):
        successor = lambda i: (i//5)*5 + (i+1) % 5
        if any(successor(i) in slots for i in slots):
            continue
        require(sum(i < 5 for i in slots) == 2)
        placements += 1
    require(placements == 25)
    # After fixing the repeated Bob answers, one singleton and five triples
    # remain. For every nonempty subcollection, the path homology lower
    # bound exceeds the weight required by the chain obstruction.
    groups = (1, 3, 3, 3, 3, 3)
    for count in range(1, len(groups)+1):
        for sizes in combinations(groups, count):
            require(sum(sizes) > 3*(count-1))
    print("PASS unique component count, 25 companion placements, 63 group subsets")


if __name__ == "__main__":
    identities()
    bounds()
    graph()
