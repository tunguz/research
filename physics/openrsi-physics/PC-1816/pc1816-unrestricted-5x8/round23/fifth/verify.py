"""Check the free-fifth cubic exclusion for companion tilt at most 29/100."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def check(ok, message):
    if not ok:
        raise ValueError(message)


def realify(x, y):
    """Integer representation of a complex matrix X+iY on real and imaginary parts."""
    return ([a + [-v for v in b] for a, b in zip(x, y)]
            + [b + a for a, b in zip(x, y)])


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def trace(a):
    # The realification has twice the real part of the complex trace.
    t = sum(row[i] for i, row in enumerate(a))
    check(t % 2 == 0, "realified trace")
    return t // 2


def cubic(g, weights):
    gh = [[value*weights[j % 3] for j, value in enumerate(row)] for row in g]
    gh2 = matmul(gh, gh)
    twice_sigma = trace(gh)**2 - trace(gh2)
    check(twice_sigma % 2 == 0, "integral second symmetric function")
    return trace(matmul(g, gh2)) + (twice_sigma // 2)*trace(g)


def check_identities():
    # General Hermitian G. Scale the diagonal forms by 100 to keep integer arithmetic.
    t, k = 29, 100
    for indices in combinations_with_replacement(range(9), 3):
        a, c, b, m, n, u, v, x, y = [indices.count(i) for i in range(9)]
        g = realify([[a, m, u], [m, c, x], [u, x, b]],
                    [[0, n, v], [-n, 0, y], [-v, -y, 0]])
        s = a+c
        d = a*c-m*m-n*n
        norm_u = u*u+v*v
        norm_x = x*x+y*y
        norm_q = norm_u+norm_x
        mixed = u*(m*x-n*y)+v*(m*y+n*x)
        qaq = a*norm_u+c*norm_x+2*mixed
        rhs = (k*k*b**3-t*k*b*s*(s+b)+t*t*s**3+t*t*(b-2*s)*d
               +(t*t-2*t*k)*qaq+((k*k-k*t)*b+k*t*s)*norm_q)
        check(cubic(g, (t,t,-k)) == rhs, "rank-three cubic block expansion")

        # Use the (u,w) block and its exterior column (h,conj(G_vw)).
        det_c = a*b-norm_u
        tr_ch = -k*a+t*b
        tr_c2h = -k*a*a+t*b*b+(t-k)*norm_u
        qhchq = k*k*a*(m*m+n*n)+t*t*b*norm_x-2*k*t*mixed
        rhs = tr_ch*tr_c2h+qhchq-k*t*det_c*c
        check(cubic(g, (-k,0,t)) == rhs, "rank-two planar identity")
    # Any difference is homogeneous cubic. Values at 3e_i, 2e_i+e_j,
    # e_i+2e_j, e_i+e_j+e_k determine all its monomial coefficients.
    print("Both complex Hermitian cubic identities verified on all 165 polarizing triples.")


def check_geometry():
    # A complex qubit selection (10,2+5i) has tilt exactly 29/100.
    # Its companion (-(2-5i),10) exchanges the two squared magnitudes.
    t, k = 29, 100
    p, q = 10**2, 2**2+5**2
    check(Q(q, p) == Q(t, k) and Q(p, p+q) == Q(100, 129), "tilt and overlap")
    check(-k*q+t*p == 0 and t*p-k*q == 0, "two limiting qubit compressions")
    # Moving toward its nearest coordinate increases both compression lower bounds.
    check(t+k > 0 and 0 < t < k, "slope and signs")


def check_split():
    t, r = Q(29,100), Q(811,1000)
    check(r*r > t and r > t and r > Q(1,4), "planar-test domain")
    gap = (r-t)*(r*r-t)-t*r*r
    check(gap == Q(843551,10**9) and gap > 0, "large-r planar obstruction")
    check(1-2*t*r > 0 and 1-Q(3,4)*t > 0, "trace and small-r cubic signs")
    check(4-t-6*t*r > 0, "cubic monotonicity")
    gap = 1-2*t*r-t*(4-t)*r*r+4*t*t*r**3
    check(gap == Q(3544206021,2500000000000) and gap > 0, "small-r cubic obstruction")
    print("Tilt ≤ 29/100: every marginal fails for every complex fifth basis.")


def check_radius():
    t, cut, radius = Q(1,4), Q(4,5), Q(1,12000)
    a_min, b_min = cut/(1+2*cut), 1/(1+2*cut)
    planar = a_min**3*((1-t/cut)*(1-t/cut**2)-t/cut)
    cubic = 1-2*t*cut-t*(4-t)*cut**2+4*t*t*cut**3
    axial = b_min**3*min(1-Q(3,4)*t, cubic)
    check(4-t-6*t*cut > 0 and 1-2*t*cut > 0, "perturbed axial domain")
    check(a_min*(1-t/cut) == Q(11,52) and b_min*(1-2*t*cut) == Q(3,13),
          "trace margins")
    check(3*radius < min(Q(11,52), Q(3,13)), "perturbed trace sign")
    check(planar == Q(109,35152) and axial == Q(16,2197), "normalized cubic gaps")
    check(36*radius < min(planar, axial), "perturbed cubic sign")
    print("Tilt ≤ 1/4: all-state exclusion persists at projector radius 1/12000.")


if __name__ == "__main__":
    check_identities()
    check_geometry()
    check_split()
    check_radius()
