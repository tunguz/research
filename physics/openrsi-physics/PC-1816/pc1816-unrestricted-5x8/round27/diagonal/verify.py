"""Exact asymmetric population and slope cover. Use Python's standard library."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Moment:
    """Trace obstruction over [x,X]/d by [y,Y]/d. Witness entries share scale h."""

    def __init__(self, x, y, d):
        self.x = x
        self.y = y
        self.d = d
        self.cubic = d**3, x**3, y**3, (d+x+y)*x*y
        self.cost = (d+x+y+2)*d, (x+1)*(y+1)*d

    def excludes(self, a, b, z, h):
        upper = a*(self.x+1) + b*(self.y+1)
        if upper >= h*self.d:
            return False
        base, left, right, cross = self.cubic
        trace, coupling = self.cost
        return (h*h*base + a*a*left + b*b*right + a*b*cross
                > trace*upper*h + coupling*z*z)

    def tilted(self, r, s, t, n):
        if r >= s:
            return False
        for step in range(1, 17):
            num = (s-r)*step  # z = num/(32*n).
            a = max(16*r*r+r*num, 16*s*s-s*num)  # a/(16*n^2).
            h = 64*a*n*n
            if self.excludes(4*a*a, t*t*(64*a+num*num), 2*a*n*num, h):
                return True
        return False


def surviving_slopes(x, y, d, n, groups):
    """One-plane upper bounds on (larger slope, smaller slope, strip half-width sum)."""
    # Plane (u,w) has true population x' in [x/d,(x+1)/d].
    # The other anchor has y' in [y/d,(y+1)/d]. Choose P strictly below (x')^2/y'.
    P = Fraction((10**9-1)*x*x, 10**9*(y+1)*d)
    p, h = P.as_integer_ratio()
    n2 = n*n
    envelope = []
    for group in range(groups):
        first, past = group*n//groups, (group+1)*n//groups
        rows = []
        for j in range(first, n):
            if 4*x*x*j*j > (y+1)*d*(n2+j*j):
                continue
            for i in range(first, min(j+1, past)):
                rs = (i+1)*(j+1)
                t1, t2 = x*n2-d*rs, x*x*n2-d*d*rs
                if (t1 > 0 and t2 > 0
                        and 4*t1*t2 > (x+1)*(y+1)*d*n2*(i+j+2)**2):
                    continue
                if 4*p >= h and 4*p*j*j >= h*n2:
                    lhs = (2*(i+1)**2+n2)*h-4*p*n2
                    if lhs <= 0 or lhs*lhs*j*j <= n2*(4*p*n2-h*j*j)*(4*p*j*j-h*n2):
                        continue
                width = None if i == 0 else Fraction((i+j)*(i*j+n2), 4*n*i*j)
                rows.append((j+1, past, width))
                break  # Width decreases with the smaller slope inside this group.
        maximum = 0
        for row in reversed(rows):
            width = row[2]
            if width is None:
                envelope.append(row)
                break
            if width > maximum:
                envelope.append(row)
                maximum = width
    return envelope


def narrow_product(l, m, x, y, d):
    num = l.numerator*m.numerator
    den = l.denominator*m.denominator
    return num < den or (num-den)**2*d*d < x*y*den**2


def circle_bound(width, pop, other):
    # Upper bound on L^2*(y'/x')^2 at the population cell endpoints.
    if width is None or pop == 0:
        return None
    return ((width.numerator*(other+1))**2, (width.denominator*pop)**2)


def disk_pencil(A, B, x, y, d):
    """Clear denominators in B*t_hi^3 + Y*t_hi < A + x_lo*t_lo^2."""
    a, c = A
    b, e = B
    t = a*d-y*c
    if t <= 0:
        return True
    v = c*d
    low = max(0, t-c)
    return b*t**3*d < e*v*((a*d*d-(y+1)*t)*v + x*low*low)


def covered(k, l, d, n, groups):
    left = Moment(k, l, d)
    if (4*(k+l+2) <= 3*d or left.excludes(1, 1, 0, 1)):
        return True
    if n == 0:
        return False
    right = Moment(l, k, d)
    us = surviving_slopes(k, l, d, n, groups)
    vs = surviving_slopes(l, k, d, n, groups)
    us = [(s,r,w,circle_bound(w,k,l)) for s,r,w in us]
    vs = [(t,q,w,circle_bound(w,l,k)) for t,q,w in vs]
    for s,r,wu,A in us:
        for t,q,wv,B in vs:
            if left.excludes(s*s, t*t, 0, n*n):
                continue
            if wu is not None and wv is not None and narrow_product(wu, wv, k, l, d):
                continue
            if A is not None and B is not None:
                if disk_pencil(A, B, k, l, d) or disk_pencil(B, A, l, k, d):
                    continue
            if left.tilted(r,s,t,n) or right.tilted(q,t,s,n):
                continue
            return False
    return True


def check_trace_identities():
    # The interpolation grid exceeds the separate degrees of each variable.
    # tr(GHGHG) + tr(G) sigma_2(GH) in direct diagonal coordinates.
    def traced(x, y, ha, hb, hc, z):
        pop = (x,y,1)
        hh = (ha,hb,hc)
        tr = sum(g**3*h*h for g,h in zip(pop,hh)) + x*(1+x)*z*z
        sig = ha*hb*x*y + ha*hc*x + hb*hc*y - x*z*z
        return tr + (1+x+y)*sig
    for x,y,a,b,z in product(range(4),range(4),range(3),range(3),range(3)):
        planar = (x-b)*(x*x-b)-x*y*(b+z*z)
        require(traced(x,y,-1,0,b,z) == planar, "planar trace polynomial")
        combined = 1+a*a*x**3+b*b*y**3 + (1+x+y)*(a*b*x*y-a*x-b*y)-x*y*z*z
        require(traced(x,y,a,b,-1,z) == combined, "coupled trace polynomial")


def check_population_tails():
    # At x >= 5/6 these rational constants give the two planar cases.
    x, P = Fraction(5,6), Fraction(104,125)
    b = 1/(4*P)
    require(P < x and P*P > Fraction(1,2), "fixed-circle radius")
    require(x > b and x*x > b and (x-b)*(x*x-b) > x*x*b, "small-slope tail")
    total = Fraction(3,4)
    require((1-total/2)*(1-total/2-total**2) > 0, "lower sum endpoint")


def main():
    check_trace_identities()
    check_population_tails()
    chart = {}
    for row in json.loads(Path(__file__).with_name("cells.json").read_text()):
        require(len(row) == 5 and all(type(i) is int for i in row), "integer certificate row")
        k,l,d,n,g = row
        require(0 <= l <= k and d >= 12 and ((n,g) == (0,0) or 1 <= g <= n),
                "ordered population cell and slope partition")
        require((k,l,d) not in chart, "unique population cell")
        chart[k,l,d] = n,g
    count = len(chart)
    deepest = max(d for _,_,d in chart)
    stack = [(k,l,12) for k in range(10) for l in range(k+1)]
    while stack:
        k,l,d = stack.pop()
        parameters = chart.pop((k,l,d), None)
        if parameters is not None:
            require(covered(k,l,d,*parameters), f"surviving slope pair in ({k},{l})/{d}")
        else:
            require(d < deepest, f"uncovered population cell ({k},{l})/{d}")
            stack.extend((2*k+i,2*l+j,2*d) for i,j in product(range(2),repeat=2)
                         if 2*l+j <= 2*k+i)
    require(not chart, "extraneous population cells")
    print(f"PASS {count} closed population cells, finest side 1/{deepest}; "
          "all ordered companion slopes and both azimuths.")


if __name__ == "__main__":
    main()
