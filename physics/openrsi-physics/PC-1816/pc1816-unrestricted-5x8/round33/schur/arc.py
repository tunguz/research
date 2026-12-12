"""Exact two-list certificate for the closed symmetric arc 9/10 <= C <= 1."""
from fractions import Fraction as F
from pathlib import Path

from verify import cover, require, upper_root, PREC


def lower_root(x):
    return upper_root(x) - F(1, PREC)


def planar(a, b, x, p):
    """Lower bound for p*s-x*sqrt(2*s*(1-s)) throughout [a,b]."""
    if x <= 0:
        return p*a - x*lower_root(2*a*(1-a))

    def increasing(s):
        return 2*p*p*s*(1-s) >= x*x*(1-2*s)**2

    if increasing(a):
        return p*a - x*upper_root(2*a*(1-a))
    if not increasing(b):
        return p*b - x*upper_root(2*b*(1-b))
    return (p - upper_root(p*p + 2*x*x)) / 2


def prove(P, Q, cost):
    require(P > 0 and Q > 0 and cost > 0 and P*Q > 300*cost,
            ('insufficient arc bound', P, Q, cost))


def replay(a, b, first, second):
    ends = []
    for s in (a,b):
        high = upper_root(s*(1-s)/2)
        ends.append((s, high-F(1, PREC), high))

    def joint(e, r, u, cost):
        # e is the anchor trace and r bounds the product of coupling moduli.
        # For u >= 0 the expression decreases, and for u < 0 it is concave.
        p = 1 + e/2 - r
        require(p >= 0, 'nonmonotone coefficient')
        z = min(-5*s*p - 10*u*(high if u >= 0 else low)
                for s, low, high in ends)
        prove(10 - F(11,2)*e - r + z, 100 - F(61,2)*e - 11*r + 15*z, cost)

    def classify(forms, allow_extreme):
        regular = []
        extreme = 0
        for x, y, z, t in forms:
            require(t >= 0, 'negative threshold')
            if z >= t:
                f = 5*planar(a, b, x, F(3*z-t, 2))
                prove(F(11,2)*(z+t) - 10*(z-t) + f,
                      F(61,2)*(z+t) - 100*(z-t) + 15*f,
                      x*x+y*y+z*z-t*t)
            else:
                require(z <= -t and t-z > 0, 'invalid local witness')
                alpha = F(-z-t,t-z)
                u = F(x,t-z)
                r2 = F(x*x+y*y,(t-z)**2)
                if alpha == 0:
                    require(allow_extreme and r2 > 0, 'invalid extreme form')
                    joint(2*r2, r2, 2*u, 4*r2)
                    extreme += 1
                else:
                    regular.append((alpha, u, r2/alpha, upper_root(r2)))
        return regular, extreme

    left, extreme = classify(first, True)
    right, _ = classify(second, False)
    for m, u, d, r in left:
        for n, v, f, t in right:
            joint(m*(1+f)+n*(1+d), r*t, u+v, (1+d+f)*(m+n-m*n))
    x, _ = cover(first)
    y, _ = cover(second)
    return x, y, len(left)*len(right), extreme


def main():
    rows = iter(Path(__file__).with_name('arc.txt').read_text().splitlines())

    def group():
        n = int(next(rows))
        require(0 < n <= 10000, 'invalid group size')
        return [tuple(map(int,next(rows).split())) for _ in range(n)]

    last = 0
    pairs = regular = extreme = 0
    for row in rows:
        l, h = map(int,row.split())
        require(last == l < h <= 100, 'gap in the symmetric arc')
        last = h
        x,y,r,e = replay(F(l,1000), F(h,1000), group(), group())
        print(f'PASS {l}/1000 <= 1-C <= {h}/1000, {x} + {y} axis pairs, '
              f'{r} regular pairs, {e} extreme self checks', flush=True)
        pairs += x+y
        regular += r
        extreme += e
    require(last == 100, 'incomplete arc')
    print(f'PASS 9/10 <= C <= 1, {pairs} closed axis pairs, '
          f'{regular} regular pairs, {extreme} extreme self checks')


if __name__ == '__main__':
    main()
