"""Exact bounds for a fifth POVM support direction near the common perpendicular."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


COUPLING = Q(177, 100000)
BUMP = Q(1, 500)
NEAR = Q(1, 100)


@lru_cache(None)
def slope_upper(al, au, bu):
    """Upper bound on squared larger slope in the plane of the first anchor."""
    low, high = 5792, 65536
    while low < high:
        mid = (low+high+1)//2
        radius = Q(mid, 8192)
        coupling = COUPLING*radius
        first = al-2*coupling
        second = al**2-2*(1+au)*coupling-coupling**2
        if min(first, second) > 0 and first*second > au*bu*radius**2:
            low = mid
        else:
            high = mid-1
    if low < 5793:
        return Q(1)
    return min(Q(1), 1/(4*Q(low, 8192)**2-1))


def cell(x, X, y, Y):
    if y > X:
        return 'outside'
    cost = (X+Y)*BUMP
    if X*slope_upper(x, X, Y)+Y*slope_upper(y, Y, X)+cost < 1:
        return 'diagonal'
    a, b = Q(9, 10), Q(361, 360)
    if max(a*X+b*Y, a*Y+b*X)+cost+COUPLING/10 < 1:
        return 'tilted or equatorial'
    return None


def cover():
    # The diagonal increase makes the fifth perpendicular PSD for both forms.
    require(BUMP*(1-NEAR**2) > NEAR**2 + NEAR/10, 'marked perpendicular')
    require(Q(9,10)**2 + Q(9,10)/10 == Q(9,10) == 1-Q(1,10), 'tilted anchor')
    require(1+Q(1,20)**2/Q(9,10) == Q(361,360), 'opposite Schur bound')
    require(Q(59,100)/1000 < Q(1,39) and 3*Q(59,100)/1000 == COUPLING,
            'coupling in trace-one units')
    require(Q(1,20)/Q(59,100) > Q(1,12), 'population floor')
    counts = Counter()
    depth = 0
    stack = [(Q(1,12), Q(1), Q(1,12), Q(1), 0)]
    while stack:
        x, X, y, Y, level = stack.pop()
        outcome = cell(x, X, y, Y)
        if outcome:
            counts[outcome] += 1
            depth = max(depth, level)
            continue
        require(level < 19, f'unresolved rectangle {x,X,y,Y}')
        xm, ym = (x+X)/2, (y+Y)/2
        stack.extend((*a, *b, level+1)
                     for a, b in product(((x,xm), (xm,X)), ((y,ym), (ym,Y))))
    print(f'PASS marked fifth radius 1/1000 at w for all states; '
          f'{sum(counts.values())} closed leaves, maximum depth {depth}.')
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    cover()
