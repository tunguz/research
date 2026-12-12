"""Exact replay for the companion-arc and axisymmetric marginal bounds."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_moment_polynomials():
    """Interpolate the trace in (1) on spanning integer grids, with no CAS."""
    # For diagonal G, tr(GHGHG) is the sum of g_i^2 g_j |H_ij|^2.
    # Principal 2-minors of GH give sigma_2(GH).
    def trace(x, diagonal, coupling):
        g = (x, x, 1)
        q = sum(t**3*h*h for t, h in zip(g, diagonal)) + x*(x+1)*coupling**2
        sigma = sum(g[i]*g[j]*diagonal[i]*diagonal[j]
                    for i, j in [(0, 1), (0, 2), (1, 2)]) - x*coupling**2
        return q + sum(g)*sigma

    # The degree is <=3 in x and <=2 in each other variable. The complete
    # grids certify polynomial identities, including terms at repeated roots.
    for x, b, z in product(range(4), range(3), range(3)):
        require(trace(x, (-1, 0, b), z) == (x-b)*(x*x-b)-x*x*(b+z*z), "planar moment identity")
    for x, a, b, z in product(range(4), range(3), range(3), range(3)):
        expected = 1+(a*a+b*b)*x**3+(1+2*x)*(a*b*x*x-(a+b)*x)-x*x*z*z
        require(trace(x, (a, b, -1), z) == expected, "coupled moment identity")
    x = F(3, 8)
    require(1-x-4*x*x > 0 and 2*x < 1, "lower tail endpoint")


def check_coherence_bound():
    x = F(5, 6)
    radius_sq = F(104, 125)
    epsilon = F(1, 10_000)
    b = 1 / (4 * radius_sq)
    require(F(1, 2) < radius_sq**2 and radius_sq < 1, "arc radius bounds")
    require(x > b and x*x > b, "planar trace and moment signs")
    require((x-b)*(x*x-b) > x*x*b, "planar coherence contradiction")
    require(1-2*epsilon*(1+1/x) > 0, "positive coherence factor")
    require(x*(1-2*epsilon)*(1-2*epsilon*(1+1/x)) > radius_sq, "upper tail contradiction")


def one_plane(k, denominator, bins, first=0, last=None):
    """Bound slope pairs with multiplicative width and diagonal-form coefficients."""
    if last is None:
        last = bins
    n2 = bins**2
    d = denominator
    # Squared test-circle radius P, strictly smaller than every x on this cell.
    p, h = 1000*k-1, 1000*d
    require(4*p >= h, "circle radius covers the two arcs")
    # At most one envelope point per larger-slope bin. None denotes an unbounded width.
    by_bin = []
    for j in range(bins):
        s2 = j*j
        for i in range(first, min(last, j+1)):
            # Slope upper ends (i+1)/bins, (j+1)/bins.
            product = (i+1)*(j+1)
            t1 = k*n2-product*d
            t2 = k*k*n2-product*d*d
            if t1 > 0 and t2 > 0 and 4*t1*t2 > k*k*d*n2*(i+j+2)**2:
                continue
            # Circular-arc condition, worst at r upper and s lower.
            if 4*p*s2 >= h*n2:
                lhs = (2*(i+1)**2+n2)*h-4*p*n2
                if lhs <= 0 or lhs*lhs*s2 <= n2*(4*p*n2-h*s2)*(4*p*s2-h*n2):
                    continue
            # Round 23's one-plane tilt constraint.
            if 4*k*s2 > d*(n2+s2):
                continue
            # Width upper bound decreases with the smaller slope index i.
            width = None if i == 0 else (
                F(i+j, bins)+F(bins, i)+F(bins, j)
            )/4
            by_bin.append((F(j+1, bins), width))
            break

    envelope = []
    for coeff, width in reversed(by_bin):
        if not envelope or width is None or width > envelope[-1][1]:
            envelope.append((coeff, width))
        if width is None:
            break
    return envelope


def disk_pencil(a, b, x, upper):
    """Rule out the two fifth-ray disk inequalities by averaging their linear bound."""
    if a is None or b is None:
        return False
    A, B = a*a, b*b
    t = A-x
    return t <= 0 or B*t**3+upper*t < A+x*max(A-upper, 0)**2


def positive_trace_sum(a, b, z, x, upper):
    # H_uw has modulus z, other off-diagonals vanish.
    return (a+b)*upper < 1 and (
        1+(a*a+b*b)*x**3+(1+2*x)*a*b*x*x > (1+2*upper)*(a+b)*upper+upper**2*z*z
    )


def tilted_form(r, s, a_other, x, upper):
    if r >= s:
        return False
    for step in range(1, 17):
        z = (s-r)*step/32
        a = max(r*r+2*r*z, s*s-2*s*z)
        b = a_other*(1+z*z/a)
        if positive_trace_sum(a, b, z, x, upper):
            return True
    return False


def covered(k, denominator, bins, groups=1):
    x, upper = F(k, denominator), F(k+1, denominator)
    envelope = []
    for group in range(groups):
        first, last = group*bins//groups, (group+1)*bins//groups
        for slope, width in one_plane(k, denominator, bins, first, last):
            envelope.append((slope, F(last,bins), width))
    for (s, r, l), (t, q, m) in combinations_with_replacement(envelope, 2):
        if l is not None and m is not None and l*m < 1+x:
            continue
        if positive_trace_sum(s*s, t*t, 0, x, upper):
            continue
        if disk_pencil(l, m, x, upper) or disk_pencil(m, l, x, upper):
            continue
        if tilted_form(r, s, t*t, x, upper) or tilted_form(q, t, s*s, x, upper):
            continue
        return False
    return True


def replay():
    check_moment_polynomials()
    check_coherence_bound()
    print("Larger anchor: population ratio >= 5/6 and relative coherence <= 1/10000 excluded.")
    counts = [0, 0, 0, 0]
    for k in range(75, 180):
        for i, groups in enumerate([1, 5, 20]):
            if covered(k, 200, 100, groups):
                counts[i] += 1
                break
        else:
            for sub in [2*k, 2*k+1]:
                if not covered(sub, 400, 200, 40):
                    raise ArithmeticError(f"uncovered cell {sub}/400")
                counts[3] += 1
    print(f"[3/8, 9/10]: half-percent cells by grouping {counts[:3]}; finer cells {counts[3]}.")


if __name__ == "__main__":
    replay()
