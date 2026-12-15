"""Independent checks of the mixed degree-one and degree-three perturbation.

Use logarithmic Maison amplitudes. The tilt has first-order lapse P1 and
zero angular trace, while the degree-three amplitude has zero lapse and
trace k P3. Test the rr and angular trace Ricci equations as exact identities.
"""
import sympy as p

from second import first_seed, br, dot, tr, t, R


def projection(j):
    """Coefficients of f*g in Pj, f*g' in Pj', f'*g' in Pj''."""
    assert j in (2, 4)
    x = p.Symbol("x")
    g, f, h = (p.legendre(i, x) for i in (1, 3, j))
    q = 1-x*x

    def ratio(v, basis, weight):
        def integral(poly):
            return p.integrate(poly.expand(), (x, -1, 1))
        return integral(v*basis*weight)/integral(basis**2*weight)

    c = ratio(f*g, h, 1)
    d = ratio(f*g.diff(x), h.diff(x), q)
    b = ratio(f.diff(x)*g.diff(x), h.diff(x, 2), q**2)
    assert ratio(q*f.diff(x)*g.diff(x), h, 1) == c*(14-j*(j+1))/2
    return c, d, b


def check_constraints(seed, j):
    from tilt import tilt, mixed, closed_mixed
    W, M = tilt(seed)
    A, F, ini, a2, beta = mixed(seed, j)
    Z, C, xi = seed.Z, seed.C, seed.xi
    c, d, b = projection(j)
    L = j*(j+1)
    Y, V, k = seed.Y, seed.P, seed.k1

    # Tilt alone. The mixed, radial and angular-trace rows hold identically.
    assert p.cancel(tr(Z*W) - 2*(2+t)) == 0
    assert p.cancel(2*xi - tr(Z*M)/2 - tr(C*W)/2 - tr(C)) == 0
    assert p.cancel(2*xi + 4 + 8*t - tr(C*W)) == 0

    # Check angular trace-free and mixed projections independently.
    assert p.cancel(a2 - b*(k-tr(Y*W)/2)) == 0
    rhs = ((2+t)*a2 + d*dot(k) - (c-2*d)*tr(Z*br(Y, W))/4
           - (d*tr(V*W)+(c-d)*tr(M*Y))/2)
    assert p.cancel(beta-rhs) == 0

    v = closed_mixed(seed, j)
    U, Q = [p.Matrix(3, 3, v[i:i+9]) for i in (0, 9)]
    dk2 = p.cancel(beta-tr(Z*U)/2)
    T = U + c*(Y*W+W*Y)/2
    J = Q + c*(br(V, W)+br(M, Y))/2
    # y^2 times the rr equation. Include e^(2a-k) in the angular
    # Laplacian and e^(2a) in the cosmological contribution.
    rr = (-dot(dk2) - (1+t)*dk2 + (2+t)*dot(a2) + xi*(L*a2 - 2*c*k)
          - tr(Z*J+c*V*M)/2 - tr(C*(T+2*c*Y))/2 - a2*tr(C))
    assert p.cancel(rr) == 0

    # Reconstruct k2 from the trace, including the lapse cross terms
    # from e^(-2a), then differentiate and compare to the mixed row.
    numerator = (dot(dk2) + (3+2*t)*dk2 - (2+t)*dot(a2) + tr(C*T)
                 - (4+8*t)*a2 - 2*c*(dot(dot(k)) + (3+2*t)*dot(k)))
    inv_xi = 1/xi
    k2 = p.cancel(numerator*inv_xi - L*a2 + 2*c*k + c*(14-L)*tr(Y*W)/4)/(L-2)
    assert p.cancel(dot(k2)-dk2) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    for j in (2, 4):
        check_constraints(first_seed(), j)
        print("PASS mixed tilt constraints, degree", j, "at all radii")
