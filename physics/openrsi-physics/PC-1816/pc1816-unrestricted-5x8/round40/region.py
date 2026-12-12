"""Test the Round 40 spectral region for perpendicular type 3."""
import argparse
from fractions import Fraction as F
from itertools import permutations
from math import prod

DET = 300
BASE = tuple(F(n, 1000) for n in (5185, 5731, 10097))
ERROR = F(1, 20)
H_MIN, H_MAX, GAP = F(10047,1000), F(10147,1000), F(646,1000)
CENTER = tuple(F(n, 77) for n in (19, 21, 37))
RADIUS = F(1, 554)


def spectrum(weights):
    """Order and normalize three positive proportional weights."""
    x = sorted(map(F, weights))
    if len(x) != 3 or x[0] <= 0:
        raise ValueError("expected three positive weights")
    return tuple(y/sum(x) for y in x)


def normalized_cubes(p):
    """Cubes of the eigenvalues after scaling the determinant to 300."""
    return tuple(DET*x**3/prod(p) for x in p)


def inside(weights):
    """Full closed strip after determinant normalization, including L = M."""
    l, m, h = spectrum(weights)
    d = l*m*h
    return (d*H_MIN**3 <= DET*h**3 <= d*H_MAX**3
            and DET*(m-l)**3 <= d*GAP**3)


def inside_box(weights, base=BASE):
    """Smaller three-interval box used to certify the trace-one radius."""
    cubes = normalized_cubes(spectrum(weights))
    return all((a-ERROR)**3 <= y <= (a+ERROR)**3 for a, y in zip(base, cubes))


def vertices(radius):
    """Six vertices of the trace-one, maximum-coordinate-error hexagon."""
    return [tuple(a+b for a, b in zip(CENTER, shifts))
            for shifts in permutations((-radius, F(0), radius))]


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def check():
    """Certify the radius with exact rationals, using monotonicity.

    For each i, the normalized cube is 300 p_i^2 / (p_j p_k).
    Moving mass to coordinate i from either other coordinate increases it.
    Its maximum and minimum therefore occur with p_i at the upper and lower
    endpoints respectively. On either edge with p_i fixed, p_j+p_k is
    fixed. The product p_j p_k varies monotonically since the two intervals
    are disjoint. Thus both extrema occur at vertices.
    """
    require(sum(CENTER) == 1 and spectrum((37,19,21)) == CENTER, "wrong center")
    require(inside(CENTER), "center outside region")
    require(tuple((a-ERROR, a+ERROR) for a in BASE) ==
            tuple((F(i,1000), F(j,1000)) for i,j in ((5135,5235),(5681,5781),(10047,10147))),
            "wrong spectral cutoffs")
    # The product-normalized box lies in the strip by endpoint arithmetic.
    require(BASE[2]-ERROR == H_MIN and BASE[2]+ERROR == H_MAX
            and BASE[1]-BASE[0]+2*ERROR == GAP, "box containment")
    # Rational test cases on and just beyond the H and M-L boundaries.
    step = F(1, 10**8)
    for h in (H_MIN-step, H_MIN, H_MAX, H_MAX+step):
        l = F(53,10)
        m = DET/(l*h)
        require(0 < m-l < GAP and m < h and inside((m,h,l)) == (H_MIN <= h <= H_MAX),
                "height boundary")
    for gap in (GAP-step, GAP, GAP+step):
        l = F(514,100)
        m = l+gap
        h = DET/(l*m)
        require(m < h and H_MIN < h < H_MAX and inside((h,m,l)) == (gap <= GAP),
                "gap boundary")
    require(inside((27,27,50)) and not inside_box((27,27,50)), "equal lower pair")
    larger = F(1, 553)
    require(1/RADIUS == 1/larger+1 and CENTER[0] > larger > RADIUS > 0 and
            all(y-x > 2*larger for x,y in zip(CENTER, CENTER[1:])),
            "vertex monotonicity requires positive disjoint intervals")
    points = vertices(RADIUS)
    require(len(set(points)) == 6, "expected six vertices")
    for p in points:
        require(sum(p) == 1 and max(abs(a-b) for a,b in zip(p,CENTER)) == RADIUS,
                "invalid vertex")
        require(inside_box(p) and inside(p), ("outside the box", p))
    witness = (CENTER[0]+larger, CENTER[1], CENTER[2]-larger)
    require(witness in vertices(larger) and not inside(witness)
            and normalized_cubes(witness)[2] < (BASE[2]-ERROR)**3,
            "missing larger-radius counterexample")
    print("PASS  Normalized height and gap endpoints, lower-pair equality and box containment")
    print("PASS  (19, 21, 37) / 77 and all six vertices at trace-one radius 1/554")
    print("PASS  At radius 1/553 the (+, 0, −) vertex falls below 10.047 after scaling.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="verify both trace-one radii")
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
        print("Round 40 excludes perpendicular type 3 for every eigenbasis.")
    else:
        print("Outside the Round 40 spectral region. No conclusion from this test.")


if __name__ == "__main__":
    main()
