"""Round 33. Exact two-plane proof on a trace-one operator ball of radius 1/840."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def upper_root(x):
    """Outward rational bound, used only for nonnegative terms."""
    x = F(x)
    n = isqrt((x.numerator * PREC**2) // x.denominator)
    return F(n + 1, PREC)


PREC = 10**12
DELTA = F(21, 840)
DELTA2 = (20 + DELTA) * DELTA
DMAX = 300 + 30 * DELTA
HI = upper_root(38) / 8
LO = HI - F(1, 8 * PREC)
require(0 < LO and LO**2 <= F(38, 64) <= HI**2, 'invalid radical bounds')
require(DELTA == F(1, 40) and 6 * (5+DELTA) * (10-DELTA) <= DMAX,
        'invalid perturbation or determinant bound')


def coupling(x):
    """An upper bound on 2 Re z times the center's positive iw coupling."""
    return 2*x*(HI if x >= 0 else LO)


def check(T, S, nuclear, cost):
    """T and S are lower bounds on the negative traces at the center."""
    t = T - DELTA * nuclear
    s = S - DELTA2 * nuclear
    require(cost > 0 and t > 0 and s > 0 and t*s > DMAX*cost,
            ('insufficient strict trace bound', t, s, cost))


def classify(forms):
    ordinary, extreme, regular = 0, 0, []
    for x, y, z, t in forms:
        require(t >= 0, 'negative threshold')
        if z >= t:
            n2 = x*x + y*y + z*z
            e = coupling(x)
            check(F(45*(z+t)-78*(z-t), 8)-e,
                  F(259*(z+t)-770*(z-t), 8)-15*e,
                  2*upper_root(n2), n2-t*t)
            ordinary += 1
        else:
            require(z <= -t and t-z > 0, 'invalid local witness')
            a = F(-z-t, t-z)
            u = F(x, t-z)
            r2 = F(x*x+y*y, (t-z)**2)
            if a == 0:
                require(r2 > 0, 'the zero-radius extreme is inadmissible')
                e = 2*coupling(u)
                check(F(39, 4)-12*r2-e, F(385, 4)-72*r2-15*e,
                      1+6*r2, 4*r2)
                extreme += 1
            else:
                regular.append((a, u, r2, upper_root(r2)))
    return ordinary, extreme, regular


def check_pair(left, right):
    a, x, r2, r = left
    b, y, s2, s = right
    d, e = r2/a, s2/b
    anchor = a*(1+e) + b*(1+d)
    c = coupling(x+y)
    check(F(39, 4) - F(45, 8)*anchor - c - F(3, 4)*r*s,
          F(385, 4) - F(259, 8)*anchor - 15*c - F(29, 4)*r*s,
          anchor + upper_root(1+4*(r2+s2)),
          (1+d+e)*(a+b-a*b))


def cover(forms):
    """All unordered pairs of axes on the three positive cube faces."""
    @lru_cache(maxsize=None)
    def mask(patch):
        face, depth, i, j = patch
        scale = 1 << depth
        a, b = 2*i-scale, 2*j-scale
        m = scale*scale+a*a+b*b
        p, q = 4*(a+1), 4*(b+1)
        norms = (m, m+p, m+q, m+p+q)
        bits = 0
        for k, row in enumerate(forms):
            t = row[3]
            if t:
                x, y = row[(face+1) % 3], row[(face+2) % 3]
                c = row[face]*scale + x*a + y*b
                sign = 1 if c > 0 else -1
                for dot, norm in zip((c, c+2*x, c+2*y, c+2*x+2*y), norms):
                    if sign*dot <= 0 or dot*dot < t*t*norm:
                        break
                else:
                    bits |= 1 << k
            else:
                bits |= 1 << k
        return bits

    patches = [(i, 0, 0, 0) for i in range(3)]
    stack = [(a, b) for b, a in combinations_with_replacement(patches, 2)]
    leaves = 0
    depth = 0
    while stack:
        a, b = stack.pop()
        if mask(a) & mask(b):
            depth = max(depth, a[1]+b[1])
            leaves += 1
            continue
        if a[1] > b[1]:
            a, b = b, a
        f, d, i, j = a
        require(d < 10, ('uncovered patches', a, b))
        for p in range(2):
            for q in range(2):
                stack.append((b, (f, d+1, 2*i+p, 2*j+q)))
    mask.cache_clear()
    return leaves, depth


def main():
    rows = iter(Path(__file__).with_name('forms.txt').read_text().splitlines())

    def group():
        n = int(next(rows))
        require(0 < n <= 10000, 'invalid certificate group size')
        return [tuple(map(int, next(rows).split())) for _ in range(n)]

    first, second = group(), group()
    require(next(rows, None) is None, 'trailing certificate data')
    n1, e1, left = classify(first)
    n2, e2, right = classify(second)
    require(e2 == 0, 'the second list must have no extreme forms')
    for a in left:
        for b in right:
            check_pair(a, b)
    for i, (forms, n, e, local) in enumerate(((first, n1, e1, left),
                                              (second, n2, e2, right)), 1):
        leaves, depth = cover(forms)
        print(f'Cover {i} passed {leaves} closed axis pairs at combined depth '
              f'up to {depth}, {n} ordinary, {e} extreme, {len(local)} regular forms')
    print(f'PASS {len(left)*len(right)} regular pairs and all extreme pairs, '
          f'trace-one operator radius {DELTA/21}')


if __name__ == '__main__':
    main()
