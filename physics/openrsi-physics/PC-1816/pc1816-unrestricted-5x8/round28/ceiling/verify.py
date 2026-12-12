"""Exact cover for the largest eigenvalue in the perpendicular type-3 profile."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

LIMIT = F(59, 100)
DET_CAP = LIMIT*(1-LIMIT)**2/4
SCALE = 10**8


def sqrt_lower(x):
    return F(isqrt(x.numerator*SCALE**2 // x.denominator), SCALE)


def test(w, z):
    wl, wu = w
    zl, zu = z
    pl, pu = 1-wu, 1-wl
    # z and v are the larger and smaller eigenvalues of the anchor block C.
    vl, vu = max(0, pl-zu), min(zu, pu-zl)
    if vl > vu or zu < pl/2:
        return 'outside'
    A, B = zl*vl, zu*vu
    if wl > F(1, 2) and (2*wl-1)**2 > max(0, 2-3*wl)*B:
        return 'perpendicular population'
    ab = pu**2/4
    if pl > 0:
        ab = min(ab, B*(4-3*wl)/(4*pl))
    a = (pl + sqrt_lower(max(F(0), pl**2-4*ab)))/2
    if (a+wl)*max(0, a-wu)**2 > wu*ab:
        return 'anchor populations'
    if max(zu, wu) >= LIMIT:
        return None
    det_shift = (LIMIT-zu)*(LIMIT-vu)
    for bins in (1, 4, 16):
        if column(w, (vl,zu), A, B, det_shift, bins):
            return f'column, {bins} bins'
    return None


def column(w, directions, A, B, det_shift, bins):
    wl, wu = w
    v, z = directions
    for j in range(bins):
        k = v + (z-v)*j/bins
        K = v + (z-v)*(j+1)/bins
        qmin = (LIMIT-wu)*det_shift/(LIMIT-k)
        qmax = min(wu*B/(2-K), DET_CAP/(2*(1-K)))
        if qmin > qmax:
            continue
        D = min(DET_CAP, wu*B-k*qmin)
        if D < 0:
            continue
        for t in (2, 3, 1, 4, 0):
            gain = 2*t-t*t*wu
            neg_trace = 2*wl-1 + gain*(qmin if gain >= 0 else qmax)
            gain2 = 2*t*(1-K)-t*t*(wu**2+qmax)
            neg_second = 2*wl-1+2*A + gain2*(qmin if gain2 >= 0 else qmax)
            if min(neg_trace, neg_second) > 0 and (
                    neg_trace*neg_second > max(0, 1-t*t*qmin)*D):
                break
        else:
            return False
    return True


def cover():
    counts = Counter()
    stack = [(F(0), F(0), F(1))]
    finest = 1
    while stack:
        w, z, side = stack.pop()
        mode = test((w, w+side), (z, z+side))
        if mode:
            counts[mode] += 1
            finest = max(finest, side.denominator)
        else:
            if side < F(1, 32768):
                raise ArithmeticError(('unresolved', w, z, side))
            h = side/2
            stack.extend((w+i*h, z+j*h, h) for i in (0,1) for j in (0,1))
    print(f'PASS largest eigenvalue < {LIMIT}; {sum(counts.values())} closed leaves, finest side 1/{finest}')
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    cover()
