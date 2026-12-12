"""Projected top-eigenray exclusion at spectrum (5,6,10)/21, using integers only."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
GRID = 1000
TICKS = 4096
SCALE = 10**12


def ceil_div(a, b):
    return -(-a // b)


def threshold(direction, low, high):
    """Find one valid threshold by bisection and check it with an upper bound on b*H b."""
    x, y, z = (v * TICKS for v in direction)
    norm2 = x*x + y*y + z*z

    def transverse(c):
        # 2 sqrt(C(1-C)/2) times SCALE, rounded with the sign of x.
        term = isqrt(2*c*(GRID-c) * (SCALE//GRID)**2)
        return x * (term + int(x > 0))

    left, right = transverse(low), transverse(high)

    def valid(t):
        delta = norm2 - t*t
        if delta <= 0:
            return False
        if x > 0 and 2*x*x*high > (z+t)**2 * (GRID-high):
            if z+t == 0:
                return False
            # Unconstrained maximum in sqrt(R) at C=high/GRID.
            maximum = ceil_div(SCALE*high*(z*z - t*t + x*x), GRID*(z+t))
        else:
            # Evaluate the two endpoints at R=(1-C)/2.
            maximum = max((z*(3*c-GRID)-t*(GRID+c)) * (SCALE//(2*GRID)) + h
                          for c, h in ((low, left), (high, right)))
        trace = -2*t*SCALE - maximum
        root2 = trace*trace + 2*(GRID-low)*delta*(SCALE*SCALE//GRID)
        middle = ceil_div(trace + isqrt(root2) + 1, 2)
        first = 10*t*SCALE - 5*maximum - middle
        second = 50*t*SCALE - 75*maximum - 11*middle
        return min(first, second) > 0 and first*second > 300*delta*SCALE*SCALE

    lo, hi = -1, z - int(x == 0 and y == 0)
    if hi < 0 or not valid(hi):
        return None
    while hi-lo > 1:
        mid = (lo+hi)//2
        if valid(mid):
            hi = mid
        else:
            lo = mid
    if not valid(hi):
        raise ArithmeticError('invalid witness threshold')
    return (x, y, z), hi*hi


def replay(directions, low, high):
    forms = []
    for n in directions:
        if len(n) != 3 or any(type(v) is not int for v in n) or not any(n) or n[2] < 0:
            raise ValueError('invalid direction')
        result = threshold(n, low, high)
        if result is not None:
            forms.append(result)

    @lru_cache(maxsize=None)
    def mask(patch):
        face, depth, i, j = patch
        scale = 1 << depth
        corners = []
        for a, b in product((0, 2), repeat=2):
            u, v = 2*i-scale+a, 2*j-scale+b
            corners.append((u, v, scale*scale + u*u + v*v))
        result = 0
        for k, (n, t2) in enumerate(forms):
            base, x, y = n[face]*scale, n[(face+1)%3], n[(face+2)%3]
            sign = 1 if base + x*corners[0][0] + y*corners[0][1] >= 0 else -1
            for u, v, norm2 in corners:
                dot = sign*(base + x*u + y*v)
                if t2 and (dot <= 0 or dot*dot < t2 * norm2):
                    break
            else:
                result |= 1 << k
        return result

    stack = [(b, a) for a, b in combinations_with_replacement(
        ((f, 0, 0, 0) for f in range(3)), 2)]
    closed = deepest = 0
    while stack:
        a, b = stack.pop()
        if mask(a) & mask(b):
            closed += 1
            deepest = max(deepest, a[1]+b[1])
            continue
        if a[1] > b[1]:
            a, b = b, a
        face, depth, i, j = a
        if depth >= 10:
            raise ArithmeticError(('uncovered patch pair', low, high, a, b))
        for u, v in product(range(2), repeat=2):
            stack.append((b, (face, depth+1, 2*i+u, 2*j+v)))
    mask.cache_clear()
    print(f'PASS {low}/{GRID} <= C <= {high}/{GRID}, {len(forms)} forms, '
          f'{closed} closed patch pairs, max combined depth {deepest}', flush=True)
    return closed


def main():
    table = json.loads((HERE/'normals.json').read_text())
    cuts = (0, 250, 550, 700, 730, 750)
    if set(table) != set(map(str, cuts[1:])) or SCALE % (2*GRID):
        raise ValueError('invalid cut list or scale')
    total = sum(replay(table[str(high)], low, high) for low, high in zip(cuts, cuts[1:]))
    print(f'PASS 0 <= C <= 3/4, {total} closed patch pairs in all')


if __name__ == '__main__':
    main()
