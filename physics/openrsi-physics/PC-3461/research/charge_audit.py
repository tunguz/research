"""Independent checks on the Taylor jets used in the horizon charge comparison.

Read the profiles from physics_series. Verify the original ODE, the next
Fredholm compatibility condition and both Komar integrals as rational
polynomial identities. The integration here does not use the QB boundary
formula. Run with Python 3 and SymPy, leaving assertions enabled.
"""
from sympy import QQ, jacobi
from sympy.polys.rings import ring
from physics_series import charges, profile, x as coordinate


def audit(n):
    degree = 4 - n % 2
    data = profile(n, degree)
    R, x, t = ring("x,t", QQ)

    def lift(f):
        return R.from_expr(f.subs(coordinate, x.as_expr()))

    def truncate(p):
        return R.from_dict({m: v for m, v in p.items() if m[1] <= degree})

    def inverse(p):
        a = p[0, 0]
        value = R.one
        for _ in range(degree):
            value = 1 + truncate(value * (1 - p / a))
        assert truncate(p * value / a) == 1
        return value / a

    def dx(p):
        return p.diff(x)

    def primitive(p):
        return R.from_dict({(i + 1, j): v / (i + 1) for (i, j), v in p.items()})

    def integral(p):
        F = primitive(p)
        return F.subs(x, 1) - F.subs(x, -1)

    G, Q = (sum(lift(v)*t**i for i, v in enumerate(row)) for row in data)
    assert dx(dx(Q)) == -2 + 6*G and Q.subs(x, 1) == Q.subs(x, -1) == 0
    W = truncate(dx(dx(dx(G))) * inverse(G))
    assert not dx(G).subs(x, 0)
    assert R.from_dict({(0,j):v for (i,j),v in W.items() if i == n}) == t
    equation = Q*dx(W) + 3*dx(Q)*W + 10*dx(dx(G))
    assert not truncate(equation)
    # At degree+1 the missing regular W coefficient is annihilated by
    # projection on the Jacobi eigenfunction. This checks the last G(0).
    residual = Q*dx(dx(W)) + 4*dx(Q)*dx(W) + (28*G-6)*W
    mode = lift(jacobi(n, 3, 3, coordinate))
    proj = integral(residual * mode * (1-x*x)**3)
    assert proj.get((0,degree+1), 0) == 0
    P = truncate(G*dx(Q*dx(G)*inverse(G)) + 2*G*(1-G))
    K = truncate(G*P**2*dx(Q*dx(P)*inverse(P))-2*G**2*P**2+P**3)
    assert not dx(K)
    # Write w for omega / sqrt(K), to avoid radicals throughout.
    w = primitive(inverse(G*P**2))
    span = w.subs(x, 1) - w.subs(x, -1)
    L = truncate(P*inverse(G))
    area, left, right = charges(*data)
    area2 = sum(t**i * QQ.convert(v) for i, v in enumerate(area.c))
    lengths2 = []
    for end, spin in ((-1,left), (1,right)):
        I = integral(truncate(L * (w-w.subs(x, end))))
        q = dx(Q).subs(x, end)
        length2 = truncate((4*G**2*P).subs(x,end) * inverse(q*q))
        lengths2.append(length2)
        observed = truncate(area2 * length2 * K * I**2 / 16)
        assert observed == sum(t**i * QQ.convert(v) for i, v in enumerate(spin.c))
    assert truncate(lengths2[0]*lengths2[1]*K*span**2/4) == area2
    print(f"PASS n={n} through degree {degree}: ODE, projection, area and both spins")


if __name__ == "__main__":
    for order in range(6):
        audit(order)
