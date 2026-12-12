"""Exact checks for FIXED_K_TAIL.md and ADS_VARIATION.md. The estimates and continuation are analytic."""

import sympy as s


def check_flow():
    G, L, J, p, v, r = state = s.symbols("G L J p v r")
    Z = p**2-3*p*v+3*v**2
    D = 6*G+L+J-4
    E = r*p-Z-D
    field = (G*v, L*(p-3*v), J*(3*v-2*p),
             r*p/2-Z, -2+2*G+L-r*v/2, 6*G-2-r**2/2)

    def dt(f):
        return sum(s.diff(f, x)*y for x, y in zip(state, field))

    def energy(f):
        return s.expand(f.subs(J, E+J))

    assert energy(dt(E)) == 0
    g2 = dt(v)+v**2-r*v/2
    w3 = dt(g2)-(r-v)*g2
    assert energy(dt(w3)+10*G*g2+3*r*w3/2) == 0
    m = s.symbols("m")
    gamma2 = 3*m-1
    omega2 = 6-8*m
    base = {G: m, L: 2*(1-m), J: 2*(1-2*m), p: 0, v: 0}
    assert s.expand((G*s.diff(D, G)-3*L*s.diff(D, L)+3*J*s.diff(D, J)).subs(base)) == 0
    assert s.expand((L*s.diff(D, L)-2*J*s.diff(D, J)).subs(base)-2*gamma2) == 0

    def row(f):
        return [(G*s.diff(f, G)-3*L*s.diff(f, L)+3*J*s.diff(f, J)).subs(base),
                s.diff(f, v).subs(base)]

    mat = s.Matrix([row(g2), row(w3)])
    desired = s.Matrix([[-omega2, -r],
                        [2*r*omega2, -omega2-2*gamma2+2*r**2]])
    assert (mat-desired).applyfunc(s.expand) == s.zeros(2)
    assert s.expand(mat.det()-omega2*(omega2+2*gamma2)) == 0
    print("PASS energy, transported derivatives and coordinate determinant")


def check_state():
    c, x, g, z = s.symbols("c x gamma z")
    m = (1+g**2)/3
    omega2 = (25-35*m)/4
    M = s.Matrix([[2*g, 1], [-10*m, -3*g]])
    assert s.expand((z*s.eye(2)-M).det()-(z+g/2)**2-omega2) == 0
    assert s.expand(35*m/2-s.Rational(5, 2)-35*(2*g)**2/16-omega2) == 0
    Q = x*(1-g**2*x)**2
    G = (1-2*g**2)/3+g**4*x
    assert s.expand(s.diff(Q, x, 2)-6*G+2) == 0
    assert s.cancel(G.subs(x, 1/g**2)-m) == 0
    G = m+c*x
    Q = x*x*(g*g+c*x)
    L = 2-2*G+s.diff(Q*c/G, x)
    H = G**3*L
    derivative = (s.diff(H, x)/(c*H)).subs(x, 0)
    assert s.cancel(derivative-(2-m)/(m*(1-m))) == 0
    print("PASS frequency, double-zero profiles and affine orientation")



def check_variation():
    U, H, p, y, r, q, G, L, J, logK = s.symbols("U H p y r q G L J logK")
    dU, dH, dp, dy, dr, dlogK = variations = s.symbols("dU dH dp dy dr dlogK")
    state = U, H, p, y, r, logK
    D = 6*G+L+J-4
    Z = p**2/4+3*y**2
    # Dots are fixed-s variations. G,L,J depend on U,H,logK.
    field = p, y, r*p/2-Z, -r*y/2-G+(L-J)/2, 6*G-2-r**2/2, 0
    def vary(f):
        base = sum(s.diff(f, a)*da for a, da in zip(state, variations))
        base += G*(dU/2+dH)*s.diff(f, G)
        base += L*(-dU/2-3*dH)*s.diff(f, L)
        base += J*(dlogK-dU/2+3*dH)*s.diff(f, J)
        return base
    energy = r*p-Z-D
    flux = q*(2*dp+6*y*dH-(r-p/2)*dU)
    derivative = r*q*s.diff(flux, q)/2
    derivative += sum(s.diff(flux, a)*v for a, v in zip(state, field))
    derivative += sum(s.diff(flux, da)*vary(v) for da, v in zip(variations, field))
    assert s.expand((derivative-q*J*dlogK)/q-vary(energy)-energy*dU/2) == 0
    gamma, w, t, amp, phi = s.symbols("gamma omega s rho phi", positive=True)
    mode = amp*s.exp(-gamma*t/2)*s.cos(w*t+phi)
    for delta, factor in ((amp, 1/amp), (phi, gamma/(2*w))):
        expr = s.diff(mode, t)*s.diff(mode, t, delta)-s.diff(mode, t, 2)*s.diff(mode, delta)
        assert s.simplify(expr-w**2*amp**2*s.exp(-gamma*t)*factor) == 0
    print("PASS pointwise variation and limiting oscillator flux")


if __name__ == "__main__":
    check_flow()
    check_state()
    check_variation()
