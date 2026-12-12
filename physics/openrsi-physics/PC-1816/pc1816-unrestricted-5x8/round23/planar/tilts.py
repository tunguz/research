#!/usr/bin/env python3
"""Cover the anchor-diagonal population and companion-tilt region by rational boxes."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt


MAX_TILT = Q(16,25)
ROOT_SCALE = 100000


@lru_cache(None)
def sqrt_lower(value):
    return Q(isqrt(value.numerator*ROOT_SCALE**2 // value.denominator), ROOT_SCALE)


def violation(box):
    (x,X), (y,Y), (a,A), (b,B) = box
    if X < y:
        return "population ordering"
    if 2*(X+Y)**2 + X+Y < 2:
        return "common-perpendicular bound"
    if Y < 2*(1-A)*x*x or X < 2*(1-B)*y*y:
        return "tilt"

    width = 1/sqrt_lower(1-MAX_TILT**2)
    twice_u = width + 1/sqrt_lower(1-A*A)
    twice_v = width + 1/sqrt_lower(1-B*B)
    if twice_u*twice_v < 4*(1+sqrt_lower(x*y)):
        return "two disks"

    alpha,Alpha = (1-A)/(1+A), (1-a)/(1+a)
    beta,Beta = (1-B)/(1+B), (1-b)/(1+b)
    if Alpha*X+Beta*Y < 1:
        positive = 1 + alpha**2*x**3 + beta**2*y**3 + (1+x+y)*alpha*beta*x*y
        if positive > (1+X+Y)*(Alpha*X+Beta*Y):
            return "diagonal three-dimensional form"

    for low, scale in ((x, Alpha),(y, Beta)):
        if low > scale and low*low > scale and (low-scale)*(low*low-scale) > scale*X*Y:
            return "diagonal planar form"
    return None


def cover(box, depth, counts):
    reason = violation(box)
    if reason:
        counts[reason] += 1
        return
    if depth >= 34:
        raise AssertionError("Uncovered box")
    i = (0,1,2,3,0,1)[depth % 6]
    lo, hi = box[i]
    mid = (lo+hi)/2
    for segment in ((lo,mid),(mid,hi)):
        cover(box[:i]+[segment]+box[i+1:], depth+1, counts)


def main():
    counts = Counter()
    cover([(Q(0),Q(9,10))]*2 + [(Q(0),MAX_TILT)]*2, 0, counts)
    if sum(counts.values()) != 3227:
        raise AssertionError(counts)
    print(f"PASS anchor-diagonal exclusion at all four tilts up to {MAX_TILT}: "
          f"{sum(counts.values())} closed boxes")


if __name__ == "__main__":
    main()
