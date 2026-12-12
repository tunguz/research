"""Exact checks for the two merged-pair bounds. Run with stock Python."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations


def require(condition, why):
    if not condition:
        raise ValueError(why)


def determinant_terms():
    # The off-diagonal entry (i,j) of the comparison Gram matrix is -r_ij.
    edges = [(0, 1), (0, 2), (1, 2)]
    terms = defaultdict(int)
    for p in permutations(range(3)):
        inversions = sum(p[i] > p[j] for i, j in edges)
        powers = [0]*3
        sign = (-1)**inversions
        for i, j in enumerate(p):
            if i != j:
                powers[edges.index(tuple(sorted((i,j))))] += 1
                sign = -sign
        terms[tuple(powers)] += sign
    require(terms == {(0,0,0): 1, (2,0,0): -1, (0,2,0): -1,
                      (0,0,2): -1, (1,1,1): -2}, "three-bin determinant")


def validate_pair_bound():
    # Tangency at t=1/3 gives (1+sqrt(t))^2 <= 5/2 + (11/4) s^2.
    require(Q(2,1)**2 / 3 < Q(7,6)**2 and 3 < Q(7,4)**2,
            "constant and slope of tangent upper bound")
    require(Q(2,3) < Q(5,6)**2, "traceless diagonal norm")
    L = Q(1,8)
    a, b = Q(2,3)*L, Q(5,6)*L
    c = Q(2,9) - Q(5,2)*a - a*a
    d = -(Q(5,2) + 2*a)*b
    # Since 0 <= s <= 1, replacing the negative cubic by a quadratic is safe.
    e = Q(13,3) - Q(11,4)*(a+b) - b*b
    require((c,d,e) == (Q(1,144),-Q(5,18),Q(8771,2304)), "purity polynomial")
    require(c > 0 and e > 0 and 4*c*e-d*d == Q(2371,82944),
            "purity gap for all real s")
    print("PASS sum of the two Bloch quarter-angle tangents <= 1/8")


def validate_coordinate_star():
    # Both sides of the normalized star identity have degree at most three
    # in each of x,y. Four distinct nodes per variable determine them.
    for x in map(Q, range(4)):
        for y in map(Q, range(4)):
            a = 1-x-y
            v, p = a-Q(1,2), x*y
            n = ((a+y)*a + (a+x)*a + a*a + (a+p)*a
                 + (a+y)*(x*x+a*a) + (a+x)*(a*a+y*y))
            radial = Q(219,8)*v + Q(85,2)*v*v + Q(27,2)*v**3
            require(9*n-28*(a+p) == radial+(19+18*a)*((1-a)**2/4-p),
                    "four-setting star polynomial")
    tau = Q(1,250)
    h = Q(3,200)
    t0 = lambda a: a*a + (1-a)**2/2
    require(2*(3*tau)**2 < 1, "purity error is monotone on t >= 1/3")
    require(2*(4*tau)**2 < Q(1,4)**2, "first population cutoff")
    require(max(t0(Q(1,4)),t0(Q(1,2))) <= Q(3,8), "convex purity maximum")
    require(Q(3,8) < Q(49,80)**2 and 2 < Q(10,7)**2, "square root bounds")
    require((1+Q(49,80))**2*Q(10,7)*tau < h, "three-ray population radius")
    require(9*(Q(1,2)+h) < Q(16,5)**2*(Q(1,2)-h), "four-ray perturbation")
    loss = (Q(219,8)*h+Q(27,2)*h**3)/(9*(Q(1,2)-h))
    gap = Q(28,9)-loss-3-Q(16,5)*tau
    require(gap > 0, "positive four-ray star gap")
    print(f"PASS one independently tilted parent per plane, slope <= 1/250, gap {gap}")


if __name__ == "__main__":
    determinant_terms()
    validate_pair_bound()
    validate_coordinate_star()
