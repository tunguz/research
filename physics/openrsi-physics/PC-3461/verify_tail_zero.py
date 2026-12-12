"""Exact algebra for TAIL_ZERO.md. The compactness and transversality proofs are analytic."""

import sympy as s


def check_limits():
    G, L, J, r, f, b, q = state = s.symbols("G L J r f b q")
    field = (G*f, L*(b-f), -J*(f+2*b), 6*G-2-r**2/2,
             2*G-2+L-r*f/2, 2*G-L+J-r*b/2, r*q/2)
    p = 2*f+b
    energy = r*p-(p**2-3*p*f+3*f**2)-6*G-L-J+4

    def ds(h):
        return sum(s.diff(h, x)*v for x, v in zip(state, field))

    X = q*(r-s.Rational(3, 2)*(f+b))
    assert s.expand(ds(X)-q*(1-3*J/2)) == 0
    assert s.expand(ds(G**3*L**2*J)) == 0
    assert s.expand(ds(energy)+r*energy) == 0
    potential = 35*G/2-s.Rational(5, 2)-35*r**2/16
    for sign in (-1, 1):
        xi = sign*s.sqrt(2)
        for base, value in [
            ((s.Rational(1, 2), 1, 0, xi, 0, 0), s.Rational(15, 8)),
            ((1, 0, 0, 2*xi, 0, xi), -s.Rational(5, 2)),
        ]:
            point = dict(zip(state[:-1], base))
            assert all(y.subs(point) == 0 for y in (*field[:-1], energy))
            assert potential.subs(point) == value
    print("PASS limiting states, flux, energy and mode potentials")


def check_axes():
    x, g, p, D = s.symbols("x g p D")
    G = g + (p-2*g*(1-g))*x + (D-2*(1-g)*(p-g))*x**2/2
    R = 1+s.integrate(6*G-2, x)
    Q = s.integrate(R, x)
    P = 2*G*(1-G)+s.diff(Q*s.diff(G, x), x)-Q*s.diff(G, x)**2/G
    assert s.expand(P.subs(x, 0)-p) == 0
    assert s.cancel(s.diff(P.subs(p, 0), x).subs(x, 0)-2*D) == 0
    assert s.cancel((P/G).subs(g, 0)).subs(x, 0).cancel() == D/(2*p)
    double = {g: 0, p: s.Rational(1, 4), D: s.Rational(1, 2)}
    assert G.subs(double) == x/4
    assert s.expand(Q.subs(double)-x*(1-x/2)**2) == 0
    assert s.diff(G, x, 2, D).subs(double) == 1
    assert s.diff(G.subs({D: 0, p: g}), x, g).subs(g, s.Rational(1, 2)) == 1
    print("PASS three jet faces, affine double end and transverse derivatives")


def check_scale():
    eps, rho, c, b, beta = s.symbols("epsilon rho c b beta", positive=True)
    j, K = c*eps*rho, eps**2*(1-rho**2)/b
    jac = s.Matrix([j, K]).jacobian([eps, rho])
    assert s.cancel(jac.det()+2*c*eps**2/b) == 0
    assert s.cancel(j**2/c**2+b*K-eps**2) == 0
    Hj, HK = (s.Matrix([[beta*eps**(beta-1), 0]])*jac.inv()).tolist()[0]
    assert s.simplify(Hj-beta*j*eps**(beta-2)/c**2) == 0
    assert s.simplify(HK-beta*b*eps**(beta-2)/2) == 0
    assert s.simplify(j*Hj+2*K*HK-beta*eps**beta) == 0
    print("PASS section Jacobian, two scale derivatives and weighted order")


if __name__ == "__main__":
    check_limits()
    check_axes()
    check_scale()
