"""Rational replay for three-word exclusions of mixed companion geometries."""
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


# p, t, stereographic radius of a bisecting direction, population leaf count
ROWS = (
    (F(3, 8), F(47, 100), F(7, 16), 449),
    (F(2, 5), F(39, 80), F(15, 38), 318),
    (F(9, 20), F(13, 25), F(11, 36), 194),
    (F(1, 2), F(11, 20), F(7, 39), 135),
)
# p, cap on one slope through the other anchor, cutoff on its mate, two directions
FREE = (
    (F(2, 5), F(2, 5), F(4, 5), F(3, 20), F(5, 13)),
    (F(9, 20), F(1, 4), F(22, 23), F(3, 11), F(11, 36)),
)
# p, upper limit on the other two slopes, upper limit on tan(alpha / 4)
EXAMPLES = (
    (F(3, 8), F(1), F(6, 13)),
    (F(2, 5), F(3, 4), F(5, 8)),
    (F(9, 20), F(3, 4), F(6, 11)),
    (F(1, 2), F(13, 20), F(6, 11)),
)


def z(r):
    return (1-r*r)/(1+r*r)


def x(r):
    return 2*r/(1+r*r)


def geometry():
    params = {p: (t, h) for p, t, h, _ in ROWS}
    for p, b, cutoff, h, l in FREE:
        t, _ = params[p]
        s = (1+p*p)*(1+t)-1
        check(0 < min(p,b,cutoff,h,l) and max(p,b,cutoff,h,l) <= 1, "parameter range")
        check(min(z(h), z(l)) >= s >= t > 0, "axis inclination")
        check(z(h)*z(b)-x(h)*x(b) >= t, "near basis at smaller mate slope")
        check(min(z(h), z(h)*z(cutoff)+x(h)*x(cutoff)) >= t, "smaller mate slope")
        check(z(l)*z(b) >= t and min(x(l), z(l)) >= t, "larger mate, acute angles")
        check(x(l)*x(cutoff)-z(l)*z(cutoff) >= t, "larger mate, obtuse angles")
    for p, bound, phase in EXAMPLES:
        t, h = params[p]
        check(z(h) >= (1+p*p)*(1+t)-1 >= t, "bisector inclination")
        check(z(h)*z(bound)+x(h)*x(bound)*z(phase) >= t, "bisector endpoint")


def obstruction(p, t, limits):
    al, ah, ql, qh = limits
    e = p*p
    s = (1+e)*(1+t)-1
    d = (1+t)/(1-t)
    k = 1/d
    bl, bh = max(F(0), 1-ah-qh), 1-al-ql
    if bh < 0:
        return True

    # Lower bound on the w population. Lower b, a, q in positive monomials.
    zlo = ql**2/e
    if ql > e:
        zlo += ql**5/e**2
    if zlo > 1-ql or d*al**2 > bh or bl**2 > k*(1-bl):
        return True

    if d*al > bh:
        # w lies nearer minus than plus. Keep a necessary coherence to reach zlo.
        excess = max(F(0), zlo-bh-(1-s)*max(ah-bl, 0)/2)
        cmin = max(excess**2/(1-s*s), max(F(0), zlo-max(ah,bh))**2)
        lower = d*d*al**3 + bl**3 - d*ah*bh + ((d*al-bh)*(d-1)+d*ql)*cmin
        if lower > 0:
            return True
    if bl > k*(1-bl):
        lower = bl**3 + k*k*(al**3+ql**3+al*ql) - k*bh*(1-bl)
        if lower > 0:
            return True
    return False


def cover(p, t):
    pending = [((F(0), F(1), F(0), F(1)), 0)]
    leaves = 0
    while pending:
        bounds, depth = pending.pop()
        if obstruction(p, t, bounds):
            leaves += 1
            continue
        check(depth < 42, f"unexcluded population box {bounds}")
        a,b,q,r = bounds
        if b-a >= r-q:
            m = (a+b)/2
            children = [(a,m,q,r), (m,b,q,r)]
        else:
            m = (q+r)/2
            children = [(a,b,q,m), (a,b,m,r)]
        pending.extend((child, depth+1) for child in children)
    return leaves


def check_cubics():
    # Cubics in the nine real components of a general three-dimensional Hermitian G.
    path = Path(__file__).resolve().parents[2]/"round23/fifth/verify.py"
    spec = spec_from_file_location("round23_fifth", path)
    prior = module_from_spec(spec)
    spec.loader.exec_module(prior)
    for indices in combinations_with_replacement(range(9), 3):
        a,b,q,m,n,r,s,y,z = [indices.count(i) for i in range(9)]
        g = prior.realify([[a,m,r],[m,b,y],[r,y,q]], [[0,n,s],[-n,0,z],[-s,-z,0]])
        total = a+b+q
        c, first, second = m*m+n*n, r*r+s*s, y*y+z*z
        mixed = r*(m*y-n*z)+s*(m*z+n*y)
        for p, t, _, _ in ROWS:
            ratio = (1+t)/(1-t)
            for weight in (ratio, 1/(p*p)):
                d,k = weight.as_integer_ratio()
                diagonal = d*d*a**3 + k*k*b**3 - d*k*a*b*total
                penalty = ((d*a-k*b)*(d-k)+d*k*q)*c
                outside = d*d*a*first + k*k*b*second - 2*d*k*mixed
                check(prior.cubic(g, (-d,k,0)) == diagonal+penalty+outside,
                      "rank-two cubic identity")
            d,k = ratio.as_integer_ratio()
            block = a+q
            diagonal = d*d*b**3 + k*k*(a**3+q**3) + (k*k*a*q-k*d*b*block)*total
            corr = k*k*(2*block-b)*first + (k*k-2*k*d)*(a*c+q*second+2*mixed)
            corr += ((d*d-k*d)*b+k*d*block)*(c+second)
            check(prior.cubic(g, (k,-d,k)) == diagonal+corr, "rank-three cubic identity")


def main():
    geometry()
    check_cubics()
    for p, t, _, expected in ROWS:
        s = (1+p*p)*(1+t)-1
        check(0 < t <= s < 1, "population inclination and positivity")
        count = cover(p, t)
        check(count == expected, f"population cover changed: {count}")
        print(f"PASS three-word exclusion for p={p}, t={t}, {count} closed population boxes.")
    print("PASS two azimuth-free regions with one unrestricted companion basis and four angular examples.")


if __name__ == "__main__":
    main()
