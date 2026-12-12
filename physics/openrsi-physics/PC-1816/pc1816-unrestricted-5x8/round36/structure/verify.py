"""Independent integer replay of the perturbed top-eigenray exclusion."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
GRID = 1000
SCALE = 10**12
DEN = 20  # eigenvalue errors at most 1/DEN


def ceil_div(a, b):
    return -(-a // b)


def validate(row, low, high, lower, upper):
    if len(row) != 4 or any(type(v) is not int for v in row):
        raise ValueError('malformed form')
    x, y, z, t = row
    delta = x*x+y*y+z*z-t*t
    if not 0 <= t <= z or delta <= 0:
        raise ValueError('invalid direction or threshold')

    # Maximum of a*Ha on the top-weight box, rounded upward.
    def endpoint(c):
        root = isqrt(2*c*(GRID-c)*(SCALE//GRID)**2)
        return ((z*(3*c-GRID)-t*(GRID+c))*(SCALE//(2*GRID))
                + x*(root + int(x > 0)))

    if x > 0 and 2*x*x*high > (z+t)**2*(GRID-high):
        if z+t == 0:
            raise ValueError('no finite unconstrained bound')
        top = ceil_div(SCALE*high*(z*z-t*t+x*x), GRID*(z+t))
    else:
        top = max(endpoint(low), endpoint(high))

    # Conjugate so Im(b_u conjugate(b_w)) >= 0. Dropping negative y
    # increases b*Hb and leaves a*Ha unchanged.
    y0 = max(0, y)
    d0 = x*x+y0*y0+z*z-t*t
    trace = -2*t*SCALE-top
    radicand = trace*trace+2*(GRID-low)*d0*(SCALE*SCALE//GRID)
    middle = ceil_div(trace+isqrt(radicand)+1, 2)

    if z+t:
        # Optimize over the allowed real part of b_u conjugate(b_w).
        # The unconstrained maximizer in thousandths is x*s/(z+t).
        s = F(GRID-low, GRID)
        real = max(F(lower, GRID), min(F(upper, GRID), x*s/(z+t)))
        bound = (z-t)*s+2*x*real-(z+t)*real**2/s+s*y0*y0/(z+t)
        middle = min(middle, ceil_div(SCALE*bound.numerator, bound.denominator))

    # Each signed coefficient chooses its own adverse endpoint.
    coefficients = (trace-middle, middle, top)
    ends = [n*DEN + (1 if q > 0 else -1)
            for n, q in zip((5, 6, 10), coefficients)]
    first = -sum(q*e for q, e in zip(coefficients, ends))
    second = -sum(q*e*e for q, e in zip(coefficients, ends))
    if min(first, second) <= 0 or first*second <= 300*delta*SCALE**2*DEN**3:
        raise ArithmeticError(('failed strict trace inequality', row))
    return (x, y, z), t*t


def replay(low, high, lower, upper, rows):
    forms = [validate(r, low, high, lower, upper) for r in rows]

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
                dot = sign*(base+x*u+y*v)
                if t2 and (dot <= 0 or dot*dot < t2*norm2):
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
        if depth >= 11:
            raise ArithmeticError(('uncovered patch pair', low, high, a, b))
        for u, v in product(range(2), repeat=2):
            stack.append((b, (face, depth+1, 2*i+u, 2*j+v)))
    mask.cache_clear()
    print(f'PASS C=[{low},{high}]/1000, real=[{lower},{upper}]/1000, '
          f'{len(forms)} forms, {closed} closed axis pairs, depth {deepest}', flush=True)
    return closed


def main():
    table = json.loads((HERE/'forms.json').read_text())
    bands = [(0, 250, -500, 500), (250, 550, -500, 500), (550, 700, -500, 500),
             (700, 750, -500, -245), (700, 750, -245, -135), (700, 750, -135, 500)]
    if [tuple(r[:4]) for r in table] != bands or SCALE % (2*GRID):
        raise ValueError('invalid partition or scale')
    count = sum(replay(*row) for row in table)
    print(f'PASS C <= 3/4, scaled spectral error <= 1/{DEN}, {count} closed axis pairs')


if __name__ == '__main__':
    main()
