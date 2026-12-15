"""Exact independent checks of the two unused Ricci rows near the horizon."""

import sympy as p

from shape import R, t, dot, tr, br


def check_constraints(seed, j, degree=5):
    """Test radial Ricci and the angular trace through t^degree."""
    # Compute the horizon Taylor jet without numerical arithmetic.
    rs = sum(t**i/(i*(i+1)) for i in range(3, degree+1))

    def truncate(a):
        return sum(c*t**k for (k,), c in p.Poly(a, t).terms() if k <= degree)

    A, F = seed.system(j)
    coeff = [A.applyfunc(lambda a: a.coeff(t, k)) for k in range(3)]
    assert (A - sum((t**k*b for k, b in enumerate(coeff)), p.zeros(18))).expand().is_zero_matrix
    F = F.subs(R, rs).applyfunc(truncate)
    v = [seed.horizon(j)]
    for i in range(1, degree+1):
        b = F.applyfunc(lambda z: z.coeff(t, i)) + (i-1)*v[-1]
        for k in range(1, min(i, 2)+1):
            b += coeff[k]*v[-k]
        v.append((i*p.eye(18)-coeff[0]).inv()*b)
    v = sum((t**i*b for i, b in enumerate(v)), p.zeros(18, 1))
    U, Q = [p.Matrix(3, 3, v[i:i+9]) for i in (0, 9)]
    Z, C, xi = seed.Z, seed.C, seed.xi
    Y = seed.Y.subs(R, rs).applyfunc(lambda z: z.series(t, 0, degree+1).removeO())
    V = seed.P.subs(R, rs).applyfunc(lambda z: z.series(t, 0, degree+1).removeO())
    k = seed.k1.subs(R, rs)
    f, b = seed.angular[j]
    L = j*(j+1)
    y2 = (Y*Y).applyfunc(truncate)
    a = -b*tr(y2)/4
    dk = truncate((2+t)*a - tr(Z*U)/2 - f*tr(V*Y)/4)
    h = truncate(tr(C*(U+f*y2/2)))
    pair = 2*tr(Z*Q) + f*tr(Z*br(V, Y)) + f*tr(V*V)
    # y² times the rr equation, using x*xi=t+s*xi.
    radial = (-dot(dk) - (1+t)*dk - f*dot(k)**2/2 + (2+t)*dot(a) + L*xi*a
              - pair/4 + 6*(t+seed.s*xi)*a - h/2)
    assert truncate(radial) == 0
    # Solve the angular trace equation algebraically for k_2, then
    # differentiate and compare to the independent mixed equation.
    shift = 10*seed.s1*xi*k if j == seed.ell else 0
    trace = (dot(dk) + (3+2*t)*dk + f*dot(k)**2 - (2+t)*dot(a)
             + h + shift - (4+8*t)*a)
    inv_xi = seed.h*sum(t**i for i in range(degree+1))
    k2 = truncate(trace*inv_xi + (seed.L-1)*f*k**2 - L*a
                  + (seed.L-L*p.S.Half)*f*tr(y2)/4)/(L-2)
    assert truncate(dot(k2)-dk) == 0
