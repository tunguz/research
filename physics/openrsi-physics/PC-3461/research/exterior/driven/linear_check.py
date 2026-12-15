"""Compare tilt.py directly with the split Kerr–AdS family in AdS units."""
from tilt import tilt, first_seed, eq, p, t, mu, dot, br, D


def check():
    seed = first_seed()
    W, V = tilt(seed)
    s, c = seed.s, seed.h
    m, d, e = [v.subs(eq.s, s) for v in (eq.M, eq.d, eq.e)]
    a2 = d/m
    xi = 1-a2
    r2 = xi*s-a2
    assert (a2, xi, r2) == (p.Rational(33, 128), p.Rational(95, 128),
                             p.Rational(3, 16))
    x, delta = p.symbols("x delta")
    q = 1-mu**2
    R = xi*x-a2
    U = R+a2-xi*mu*delta
    # The mass and extremal radius have zero first variation under the split.
    radial = (1+R)*(R+a2)**2/R
    assert p.cancel(radial.diff(x).subs(x, s)) == 0
    assert p.cancel(radial.subs(x, s)-m*xi**3) == 0
    det = (x-s)**2*(x+1+2*s)/x
    assert p.cancel(R*(radial-m*xi**3)/xi**3-det*x) == 0
    assert -s/c*xi/(r2+a2) == -p.Rational(5, 14)

    # beta equals the variation of Omega_2-Omega_1 in scaled time.
    chi = xi/(2*a2)
    beta = 2*(chi-1/s)/(s**2+d)
    assert beta == -p.Rational(625, 1584)
    # Expand the nonrotating Kerr orbit metric pulled back to dT,eta,dphi.
    # The latitude shift cancels the degree-one base trace.
    u = mu+q*delta/2
    time = p.Matrix([1, 0, 0])
    orbit = -(1+x)*(1+delta*mu)/e * time*time.T
    mass_form = (1+delta*mu)*time
    for sign in (-1, 1):
        weight = (1+sign*u)/2
        form = p.Matrix([sign*delta*beta/2, 1, (sign-mu)/2])
        orbit += (x+sign*delta*(x+1))*weight*form*form.T
        mass_form -= d*weight*(1+sign*delta*(1+chi))*form
    orbit += (1+mu*delta/x)/(d*x) * mass_form*mass_form.T
    g0 = orbit.subs(delta, 0).applyfunc(p.cancel)
    variation = orbit.diff(delta).subs(delta, 0).applyfunc(p.cancel)
    gram = g0[:2, :2]
    assert gram == p.Matrix([[(-1-x+m/x)/e, -1/x],
                             [-1/x, x+d/x]]).applyfunc(p.cancel)
    assert g0[:2, 2].is_zero_matrix and p.cancel(g0[2, 2]-q*x/4) == 0
    dl = (variation[:2, :2]/mu).applyfunc(p.cancel)
    dd = p.cancel(p.trace(gram.inv()*dl))
    assert dd == p.cancel(2+1/x)
    assert p.cancel(dl[1, 1]/gram[1, 1]).subs(x, s) == p.Rational(16, 3)
    assert p.limit(dl[1, 1]/gram[1, 1], x, p.oo) == 1
    da = (-gram.inv()*variation[:2, 2]/q).applyfunc(p.factor)
    assert p.limit(da[0], x, p.oo) == e*beta/4 == -p.Rational(6, 25)
    assert p.limit(da[1], x, p.oo) == -p.Rational(3, 4)
    # Check all three diagonal components of the quotient metric.
    dtheta = U/(xi*(1+delta*mu))*u.diff(mu)**2/(1-u**2)
    assert p.cancel(dd+U.diff(delta)/U.subs(delta, 0)/mu-2) == 0
    assert p.cancel(dd*mu+dtheta.diff(delta).subs(delta, 0)*q/x) == 0
    assert p.cancel(dd*mu+variation[2, 2]/g0[2, 2]) == 0
    print("PASS  Kerr split, polar gauge, horizon amplitude and boundary relabeling")

    # Direct curl dualization from the Kerr connection in this gauge.
    w = p.Matrix([-1/x, -x+d/x])
    dw = (-2*det*gram*da.diff(x)).applyfunc(p.factor)
    eq.equal(dw.diff(x)-(dd+1)*w.diff(x)+(dl[:, 1]+4*gram*da)/x)
    assert dw.subs(x, s).is_zero_matrix
    # Recover the entire frame matrix, including its lower row by symmetry.
    S = eq.S.subs({eq.s: s, eq.y: x-s})
    def maison(lam, twist, determinant):
        col = twist.col_join(p.Matrix([-1]))
        return p.diag(lam, 0)-col*col.T/determinant
    H = maison(gram, w, det)
    H1 = maison(gram+delta*dl, w+delta*dw, det*(1+delta*dd))
    variation = H1.diff(delta).subs(delta, 0)
    X = (H.inv()*variation).applyfunc(p.cancel)
    frame = (S*X*S.inv()).applyfunc(p.factor)
    eq.equal(frame-W.subs(t, (x-s)/(x-s+c)))
    eq.equal(dot(W)+br(seed.Z-D, W)-V)
    pole = p.cancel((1-t)*W[0, 1]).subs(t, 1)
    assert pole == p.Rational(168, 125)
    assert -pole/c == e*beta/2
    print("PASS  twist dualization, full W and V, rigid rotation and pole normalization")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
