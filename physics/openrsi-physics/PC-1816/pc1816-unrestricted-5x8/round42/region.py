"""Exact Round 42 spectral membership for perpendicular type 3."""
import argparse
from fractions import Fraction as F
from itertools import permutations
from math import prod

DET = 300
R37 = tuple((n-F(1,20), n+F(1,20)) for n in (5,6,10))
# Each strip specifies the lower and upper H endpoints and the largest M-L.
R40 = (F(10047,1000), F(10147,1000), F(646,1000))
R41 = (F(942,100), F(10147,1000), F(646,1000))
R42 = (F(942,100), F(1005,100), F(11,10))
CENTER = tuple(F(n,82) for n in (20,23,39))
RADIUS = F(1,361)


def spectrum(weights):
    """Normalize three positive proportional eigenvalues in any order."""
    p = sorted(map(F, weights))
    if len(p) != 3 or p[0] <= 0:
        raise ValueError("expected three positive weights")
    return tuple(v/sum(p) for v in p)


def cubes(p):
    """H cubed and (M-L) cubed after scaling the determinant to 300."""
    l,m,h = p
    factor = DET/prod(p)
    return factor*h**3, factor*(m-l)**3


def in_strip(p, limits):
    lo, hi, gap = limits
    h3, gap3 = cubes(p)
    return lo**3 <= h3 <= hi**3 and gap3 <= gap**3


def inside(weights):
    p = spectrum(weights)
    return in_strip(p, R40) or in_strip(p, R42)


def vertices(radius):
    """Trace-one maximum-norm hexagon about (20,23,39)/82."""
    return [tuple(a+b for a,b in zip(CENTER,shift))
            for shift in permutations((-radius, F(0), radius))]


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def check_union():
    """Prove containment of Rounds 37 and 41 and check both sides of each boundary."""
    (l0,l1), (m0,m1), (h0,h1) = R37
    lo, hi, cap = R42
    require(lo <= h0 < h1 <= hi and 0 < l0 < l1 < m0 < m1 < h0
            and R41[2] < m0-l1 and m1-l0 <= cap, "Round 37 box")
    require(lo <= R41[0] < R40[0] <= hi < R41[1] <= R40[1]
            and R41[2] <= min(cap,R40[2]), "Round 41 strip")
    # Use product-300 triples at exposed boundaries of the union.
    step = F(1,10**8)
    for strip, x, y in ((R41, F(534,100), F(514,100)),
                        (R42, F(5125,1000), F(495,100))):
        a,b,e = strip
        for h in (a-step, a, b, b+step):
            m = DET/(x*h)
            require(x < m < h and m-x < e and inside((m,h,x)) == (a <= h <= b),
                    ("height boundary", strip, h))
        for gap in (e-step, e, e+step):
            m = y+gap
            h = DET/(y*m)
            require(m < h and a < h < b and inside((h,y,m)) == (gap <= e),
                    ("gap boundary", strip, gap))
    require(inside((27,27,50)) and not inside((1,1,1)), "equal lower pair")
    for example in ((5,6,10), (12,13,21), (19,21,37), (65,69,119)):
        require(inside(example), ("earlier center", example))
    print("PASS  Closed boundaries, Rounds 37 and 41 containment and earlier centers")


def check_trace_one():
    """Two trace-one rectangles in the previously checked strips.

    In coordinates z = lambda_3 and d = lambda_2 - lambda_1, the quantities
    H^3 and (M-L)^3 have denominators (1-z)^2-d^2 and z*((1-z)^2-d^2)
    after multiplying their numerators by 4. Both denominators decrease
    in z for 1/3 < z < 1 and in d for d >= 0. The numerators increase
    weakly, so two opposite corner checks suffice for each strip.
    """
    low = F(455,1000)
    for high,top,strip in ((F(4778,10000),F(522,10000),R42),
                           (F(4822,10000),F(307,10000),R41)):
        require(F(1,3) < low < high < 1-top and 0 < top and 1+top < 3*low,
                "ordered trace-one rectangle")
        for z,d in ((low,F(0)),(high,top)):
            p = ((1-z-d)/2, (1-z+d)/2, z)
            require(in_strip(p, strip), ("rectangle corner", p))
    print("PASS  0.455 <= lambda_3 <= 0.4778 and lambda_2 - lambda_1 <= 0.0522")
    print("PASS  0.455 <= lambda_3 <= 0.4822 and lambda_2 - lambda_1 <= 0.0307")


def check_radius():
    """Certify the entire hexagon in the second strip alone.

    For ordered p=(l,m,h), H^3 = 300 h^2/(l m) increases when l or m
    transfers mass to h. On either extreme h edge, l+m is fixed and
    l m increases with l. Thus both extrema occur at vertices.

    For (M-L)^3 = 300 (m-l)^3/(l m h), transfer l to m until l is
    minimal or m maximal. At fixed minimal l, transfer h to m because
    (m-l)^3/m and 1/h increase. At fixed maximal m, transfer l to h
    since l h decreases and m-l increases. The maximum is at (-r,+r,0).
    """
    require(sum(CENTER) == 1 and spectrum((39,20,23)) == CENTER, "wrong center")
    require(in_strip(CENTER,R42) and not in_strip(CENTER,R41), "wrong center coverage")
    larger = F(1,360)
    require(1/RADIUS == 1/larger+1 and CENTER[0] > larger > RADIUS > 0
            and all(y-x > 2*larger for x,y in zip(CENTER,CENTER[1:])),
            "expected positive disjoint coordinate intervals")
    points = vertices(RADIUS)
    require(len(set(points)) == 6, "expected six vertices")
    for p in points:
        require(sum(p) == 1 and max(abs(a-b) for a,b in zip(p,CENTER)) == RADIUS,
                "invalid vertex")
        require(in_strip(p,R42), ("outside the new strip", p))
    l,m,h = CENTER
    require(max(cubes(p)[1] for p in points) == cubes((l-RADIUS,m+RADIUS,h))[1],
            "wrong maximizing gap vertex")
    witness = (l-larger, m, h+larger)
    high, gap = cubes(witness)
    require(witness in vertices(larger) and high > R42[1]**3 and gap > R41[2]**3
            and not inside(witness), "missing larger-radius counterexample")
    print("PASS  (20, 23, 39) / 82 and all six vertices at trace-one radius 1/361")
    print("PASS  At radius 1/360 the (−, 0, +) vertex lies outside both strips.")


def check():
    check_union()
    check_trace_one()
    check_radius()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="verify the union and radius")
    group.add_argument("--svg", action="store_true", help="print the illustration")
    parser.add_argument("weights", nargs="*", help="three positive weights in any order")
    args = parser.parse_args()
    if (args.check or args.svg) and args.weights:
        parser.error("supply weights or choose a verification or plot option")
    if args.check:
        check()
        return
    if args.svg:
        from plot import render
        render()
        return
    try:
        p = spectrum(args.weights)
    except (ValueError, ZeroDivisionError):
        parser.error("supply three positive integers, decimals or fractions")
    print("Ordered trace-one spectrum", *p)
    if inside(p):
        print("Round 42 excludes perpendicular type 3 for every eigenbasis.")
    else:
        print("Outside the Round 42 spectral region. No conclusion from this test.")


if __name__ == "__main__":
    main()
