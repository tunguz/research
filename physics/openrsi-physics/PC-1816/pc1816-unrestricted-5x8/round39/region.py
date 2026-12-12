"""Test the Round 39 spectral region for perpendicular type 3."""
import argparse
from fractions import Fraction as F
from itertools import permutations
from math import prod

DET = 300
BASE = tuple(F(n, 100) for n in (541, 586, 947))
ERROR = F(1, 20)
CENTER = tuple(F(n, 46) for n in (12, 13, 21))
RADIUS = F(1, 568)


def spectrum(weights):
    """Order and normalize three positive proportional weights."""
    x = sorted(map(F, weights))
    if len(x) != 3 or x[0] <= 0:
        raise ValueError("expected three positive weights")
    return tuple(y/sum(x) for y in x)


def normalized_cubes(p):
    """Cubes of the eigenvalues after scaling the determinant to 300."""
    return tuple(DET*x**3/prod(p) for x in p)


def inside(weights, base=BASE):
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
    require(sum(CENTER) == 1 and spectrum((21,12,13)) == CENTER, "wrong center")
    require(inside(CENTER), "center outside region")
    require(tuple((a-ERROR, a+ERROR) for a in BASE) ==
            tuple((F(i,100), F(j,100)) for i,j in ((536,546),(581,591),(942,952))),
            "wrong spectral cutoffs")
    larger = F(1, 567)
    require(CENTER[0] > larger > RADIUS > 0 and
            all(y-x > 2*larger for x,y in zip(CENTER, CENTER[1:])),
            "vertex monotonicity requires positive disjoint intervals")
    points = vertices(RADIUS)
    require(len(set(points)) == 6, "expected six vertices")
    for p in points:
        require(sum(p) == 1 and max(abs(a-b) for a,b in zip(p,CENTER)) == RADIUS,
                "invalid vertex")
        require(inside(p), ("outside the box", p))
    witness = (CENTER[0]+larger, CENTER[1], CENTER[2]-larger)
    require(witness in vertices(larger) and not inside(witness)
            and normalized_cubes(witness)[2] < (BASE[2]-ERROR)**3,
            "missing larger-radius counterexample")
    print("PASS  (12, 13, 21) / 46 and all six vertices at trace-one radius 1/568")
    print("PASS  At radius 1/567 the (+, 0, −) vertex falls below 9.42 after scaling.")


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
        print("Round 39 excludes perpendicular type 3 for every eigenbasis.")
    else:
        print("Outside the Round 39 spectral box. No conclusion from this test.")


if __name__ == "__main__":
    main()
