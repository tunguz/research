"""Independent checks of the Hopf, strip, linear and boundary conventions."""
from pathlib import Path
import sys

import numpy as np
import sympy as sp

import axes


def section(tau):
    """Independently integrate omega' and the dimensionless Komar charge."""
    G, B, P, K, _, _, _, _ = axes._background(tau)
    nodes, wt = np.polynomial.legendre.leggauss(96)
    x = np.r_[-1, nodes, 1]
    h = axes.horizon(tau, x)
    u = (nodes[:,None]+1)*x/2
    omega = np.sqrt(K)*x/2*np.sum(wt[:,None]/(G(u)*P(u)**2),axis=0)
    D = omega[-1]-omega[0]
    np.testing.assert_allclose([h['D']], [D], rtol=2.e-14)
    np.testing.assert_allclose(h['C'], omega/D, atol=3.e-14)
    for i in (0, -1):
        np.testing.assert_allclose(h['E'][i], h['F'][i], atol=2.e-14)
        np.testing.assert_allclose(2*h['C'][i], x[i], atol=2.e-14)
    # Biaxial volume density with angular cell (2pi)^2.
    vol = np.sqrt(h['E']*h['F']*h['b'])
    d = h['k']*h['b']/h['Gamma']
    area = 2*np.sum(wt*vol[1:-1])
    spins = [np.sum(wt*(vol*d*(.5+sign*h['C']))[1:-1]) for sign in (1, -1)]
    name, row = axes._source()[tau]
    np.testing.assert_allclose([area]+spins, [row[k] for k in
        ('area','j_left','j_right')], rtol=3.e-13)
    assert max(vol)-min(vol) < 2.e-14
    # Strip angle by direct Gaussian integration in beta=arccos(x).
    theta = np.linspace(0,np.pi,31)
    beta = np.arccos(axes.isothermal(tau, np.cos(theta)))
    u = (nodes[:,None]+1)*beta/2
    angle = h['nu']*beta/2*np.sum(wt[:,None]/np.sqrt(B(np.cos(u))),axis=0)
    np.testing.assert_allclose(angle, theta, atol=3.e-14, rtol=0)
    print(name, 'area %.12f spins %.12f %.12f nu %.12f k %.12f' %
          (area,*spins,h['nu'],h['k']))


def seed():
    x = np.linspace(-1.,1.,15)
    s = 1.4
    d = s*s*(1+2*s)
    b = s+d/s
    c = 1+3*s
    # Horizon angular velocity gradient in the rotating Kerr chart.
    grad = 2*s*np.sqrt(2*s*(1+s)**2*d)/(s*s+d)**2
    h = axes.horizon(0, x)
    for field, exact in dict(Gamma=s/(4*c), E=s/4, F=s/4, C=x/2, b=b,
                             k=grad*s*np.sqrt(b)/(2*c), nu=c**-.5).items():
        np.testing.assert_allclose(h[field], exact, atol=1.e-14, rtol=0)
    # From saved shallow witnesses at +/-0.1, near-horizon amplitudes
    # should approach 1, -2, -12/25 and -57/25 per unit alpha.
    u, wt = np.polynomial.legendre.leggauss(80)
    P4 = (35*u**4-30*u**2+3)/8
    def coeffs(tau):
        h = axes.horizon(tau, u)
        R = 4*h['F']*(1-u*u)/(1-4*h['C']**2)
        v = np.array([h['Gamma']*4*c/s, h['b']/b, R/s, (h['b']+2*s*R)/b])
        return 4.5 * np.sum(v*wt*P4,axis=-1)
    estimate = 105*(coeffs(.1)-coeffs(-.1))/.2
    np.testing.assert_allclose(estimate, [1,-2,-.48,-2.28], atol=1.e-5, rtol=0)
    print("Central differences per unit alpha", estimate)


def calibration():
    """Compare compactified rational expressions with the full symbolic lift."""
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
    from lift import s, y, R, solution, e
    gram, _, dl, dd, k, da = solution()[:6]
    b = gram[1,1]
    q = gram[0,1]/b
    dc = da[1]+q*da[0]
    dx = (s+y)*(k-dd-16*dc)
    dq = sp.sqrt(e)*((dl[0,1]-q*dl[1,1])/b-q.diff(y)*dx)
    db = (dl[1,1]-b.diff(y)*dx)/b
    p = sp.Rational(7,5)
    t, r = sp.symbols("t r")
    expected = axes._profiles(t, r, sp.sqrt(266))
    for f, target in zip([dq, db], expected):
        expr = sp.factor(f.subs(s,p)).subs({y:26*t/(5*(1-t)), R:r})
        assert sp.cancel(expr-target) == 0
    assert sp.cancel(expected[0].subs({t:1,r:sp.Rational(1,3)})-
                     39*sp.sqrt(266)/35) == 0
    assert sp.cancel(expected[1].subs({t:1,r:sp.Rational(1,3)})+
                     sp.Rational(247,175)) == 0
    assert sp.cancel(expected[1].subs({t:0,r:0})+
                     sp.Rational(57,25)) == 0
    x = 1.4+np.geomspace(1.e-10,1.e10,29)
    delta_q,delta_b = axes.linear(x)
    for X,q1,b1 in zip(x,delta_q,delta_b):
        v = sp.Float(X,60)
        z = (v-p)/(v+sp.Rational(19,5))
        rx = 1+(1-z)/z*sp.log(1-z)-z/2-z*z/6
        ref = [float(a.subs({t:z,r:rx})) for a in expected]
        np.testing.assert_allclose([q1,b1/(X+931/(125*X))], ref, rtol=1.e-12)
    print("Exact fixed-R degree-four Kerr profiles agree with the lift")


def outer():
    z = np.cos(np.pi*np.arange(27)/26)
    u = z+.21*z*(1-z*z)
    du = 1+.21*(1-3*z*z)
    h = 1-2*.21*z*z-.21**2*z*z*(1-z*z)
    b = 2-z*z/8
    N2 = 4*b
    E = b*du**2/(4*h)
    F = b*h/4
    for a in [0., .031]:
        q = 1+.2*u + 2*a*(35*u**4-30*u**2+3)/8
        v = axes.boundary(z,b,u/2,E,F,q,.4,N2)
        assert abs(v['q4_unit']-a) < 2.e-13 and abs(v['time']-2.) < 1.e-13
        for k in ('rod_error','polar','fibre','lapse','shift_phi'):
            assert v[k] < 1.e-10
        assert abs(v['shift_psi']-a) < 1.e-12
    print("Boundary diagnostics under rigid shifts, time scaling, Weyl and polar changes")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable Python assertions for verification.")
    for tau in (0,-6,4):
        section(tau)
    seed()
    outer()
    calibration()
    print("PASS  axis and calibration checks")
