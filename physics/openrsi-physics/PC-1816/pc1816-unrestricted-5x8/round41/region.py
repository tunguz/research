"""Exact Round 41 spectral membership for perpendicular type 3."""
import argparse
from fractions import Fraction as F
from itertools import permutations
from math import prod

DET = 300
H_MIN, H_MAX, GAP = F(942,100), F(10147,1000), F(646,1000)
CENTER = tuple(F(n,253) for n in (65,69,119))
RADIUS = F(1,133)
R39 = ((F(536,100), F(546,100)), (F(581,100), F(591,100)), (F(942,100), F(952,100)))
R40 = (F(10047,1000), F(10147,1000), F(646,1000))


def spectrum(weights):
    """Normalize three positive proportional eigenvalues in any order."""
    p = sorted(map(F, weights))
    if len(p) != 3 or p[0] <= 0:
        raise ValueError("expected three positive weights")
    return tuple(v/sum(p) for v in p)


def cubes(p):
    """H cubed and (M-L) cubed in determinant-300 units."""
    l, m, h = p
    factor = DET/prod(p)
    return factor*h**3, factor*(m-l)**3


def inside(weights):
    h3, gap3 = cubes(spectrum(weights))
    return H_MIN**3 <= h3 <= H_MAX**3 and gap3 <= GAP**3


def vertices(radius):
    """Vertices of the trace-one hexagon in the maximum norm."""
    return [tuple(a+b for a,b in zip(CENTER, shift))
            for shift in permutations((-radius, F(0), radius))]


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def check_strip():
    """Check inclusion of the two previous exclusions and exact edge cases."""
    (l0,l1), (m0,m1), (h0,h1) = R39
    require(H_MIN <= h0 < h1 <= H_MAX and 0 < l0 < l1 < m0 < m1 < h0
            and m1-l0 <= GAP, "Round 39 box")
    lo, hi, cap = R40
    require(H_MIN <= lo < hi <= H_MAX and 0 < cap <= GAP, "Round 40 strip")
    # Test both sides of each nontrivial boundary using rational triples
    # with product exactly 300, so the expected result needs no cube root.
    step = F(1, 10**8)
    for h in (H_MIN-step, H_MIN, H_MAX, H_MAX+step):
        l = F(534,100)
        m = DET/(l*h)
        require(0 < m-l < GAP and m < h and inside((m,h,l)) == (H_MIN <= h <= H_MAX),
                "height boundary")
    for gap in (GAP-step, GAP, GAP+step):
        l = F(52,10)
        m = l+gap
        h = DET/(l*m)
        require(m < h and H_MIN < h < H_MAX and inside((h,l,m)) == (gap <= GAP),
                "gap boundary")
    require(inside((27,27,50)) and not inside((1,1,1)), "equal lower pair")
    print("PASS  Closed height and gap endpoints, lower-pair equality and Rounds 39 and 40")


def check_trace_one():
    """Enclose a rectangle directly in trace-one coordinates.

    For z = lambda_3 and d = lambda_2 - lambda_1, the denominators of
    H^3 and (M-L)^3 are (1-z)^2-d^2 and z*((1-z)^2-d^2), respectively.
    Both decrease in z for 1/3 < z < 1, and in d for d >= 0.
    """
    low, high, gap = F(455,1000), F(482,1000), F(30,1000)
    require(F(1,3) < low < high < 1-gap and 1+gap < 3*low, "ordered rectangle")
    for z,d in ((low,0),(high,gap)):
        p = ((1-z-d)/2, (1-z+d)/2, z)
        require(inside(p), ("trace-one corner", p))
    print("PASS  0.455 <= lambda_3 <= 0.482, lambda_2 - lambda_1 <= 0.030")


def check_radius():
    """Prove the radius by monotonicity in the ordered hexagon.

    The upper coordinate h grows under a transfer from l or m, and so
    does H^3 = 300 h^2/(l m). Its extrema are on the two extreme h edges.
    On each edge l+m is fixed, and l m increases with l because l<m.

    For (M-L)^3 = 300 (m-l)^3/(l m h), first transfer l to m until l is
    minimal or m maximal. At fixed minimal l, transfer h to m because both
    (m-l)^3/m and 1/h increase. At fixed maximal m, transfer l to h since
    l h decreases and m-l increases. The maximum is at shifts (-r,+r,0).
    The interval check below ensures strict ordering throughout both tests.
    """
    require(sum(CENTER) == 1 and spectrum((119,65,69)) == CENTER, "wrong center")
    require(inside(CENTER), "center outside strip")
    h3, _ = cubes(CENTER)
    require(R39[2][1]**3 < h3 < R40[0]**3, "center outside the old height gap")
    larger = F(1,132)
    require(1/RADIUS == 1/larger+1 and CENTER[0] > larger > RADIUS > 0
            and all(y-x > 2*larger for x,y in zip(CENTER, CENTER[1:])),
            "expected positive disjoint coordinate intervals")
    points = vertices(RADIUS)
    require(len(set(points)) == 6, "expected six vertices")
    for p in points:
        require(sum(p) == 1 and max(abs(a-b) for a,b in zip(p,CENTER)) == RADIUS,
                "invalid vertex")
        require(inside(p), ("outside the strip", p))
    l,m,h = CENTER
    require(max(cubes(p)[1] for p in points) == cubes((l-RADIUS,m+RADIUS,h))[1],
            "wrong maximizing vertex")
    witness = (l-larger, m+larger, h)
    high, gap = cubes(witness)
    require(witness in vertices(larger) and not inside(witness)
            and H_MIN**3 <= high <= H_MAX**3 and gap > GAP**3,
            "missing larger-radius counterexample")
    print("PASS  (65, 69, 119) / 253 and all six vertices at trace-one radius 1/133")
    print("PASS  At radius 1/132 the (−, +, 0) vertex has normalized gap above 0.646.")


def check():
    check_strip()
    check_trace_one()
    check_radius()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="verify the strip and radius")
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
        print("Round 41 excludes perpendicular type 3 for every eigenbasis.")
    else:
        print("Outside the Round 41 spectral region. No conclusion from this test.")


if __name__ == "__main__":
    main()
