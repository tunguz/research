"""Exact bending of the two j=3 zero curves and the equal-area curve."""
from pathlib import Path
import sys
import sympy as s

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[2]/'review'/'response-2026-12-14')]
import area_sign
import transverse_shift as ts

R = s.Rational
B = R(910,5973)
D = R(13,123750)
KERR = R(1003,1135134) / B
AREA = R(3683,1805895000) / D
NEW = R(1033847,205459254) / B


def tangent(name, a, derivative):
    # Specialize before solving to avoid handling symbolic tilt at sixth order.
    order = 6 if name == 'area' else 4
    old = area_sign.a
    try:
        area_sign.a = a
        g, q = area_sign.solve(order)
    finally:
        area_sign.a = old
    matched = ts.match(g,q)
    if name == 'area':
        squared = ts.charges(g,q)[0]/ts.charges(*matched)[0] - 1
        coeff = [v/2 for v in squared.c]  # only at the first nonzero order
    else:
        coeff = ts.shift(*(matched if name == 'Kerr' else (g,q)),3)
    assert not any(coeff[:-1]) and coeff[-1] != 0
    bend = -coeff[-1] / derivative
    print(f'{name}: a0 = {a} ({float(a):.14g}), C{order} = {coeff[-1]} '
          f'({float(coeff[-1]):.14g}), a2 = {bend} ({float(bend):.14g})',flush=True)
    return bend



def seed_inertia():
    # Use the symmetrized Berger blocks of ../transverse.md.
    l = s.symbols('l')
    X = R(3,5)
    t = 1+2*X
    H,b,v = s.sqrt(2*t),s.sqrt(1+t),l-2
    M = s.Matrix([[(l+t+3)/2,-H*l,b*l,0,0],
                  [-3*H/4,(l+2)/2,0,-H*v/4,b*v/4],
                  [3*b/4,0,(l+2)/2,-b*v/4,-H*v/4],
                  [0,-H,-b,(l-3*t-1)/2,0],
                  [0,b,-H,0,(l-3*t-1)/2]])
    D0 = 2*s.eye(5)+2*M/(1+3*X)
    weight = s.diag(R(3,2),2*l,2*l,l*v/2,l*v/2)
    assert (weight*D0-D0.T*weight).applyfunc(s.expand).is_zero_matrix
    for shift in [0,R(1,4)]:
        mat = D0+shift*s.eye(5)
        for size in range(1,6):
            minor = s.Poly((28*mat)[:size,:size].det(),l)
            assert all(c>0 for c in minor.shift(20).all_coeffs())
            for j in range(4):
                if size<=min(2*j+1,5):
                    val = minor.eval(j*(j+1))
                    if shift==0 and size==5 and j in [2,3]:
                        assert (val<0 if j==2 else val==0)
                    else:
                        assert val>0


def spin_fold(k,n):
    from area_sign import geometry,kerr,part,R,T,seed,a
    area,left,right = geometry()
    m,z = R.from_expr(seed),R.zero
    dm = part(kerr(m+T,z)[1],1)[0,0,0]
    dz = part(kerr(m,z+T)[1],1)[0,0,0]
    for i in range(1,5):
        _,l,r = kerr(m,z)
        u,v = part(left-l,i),part(right-r,i)
        m += (u+v)*T**i/(2*dm)
        z += (u-v)*T**i/(2*dz)
    assert kerr(m,z)[1:] == (left,right)
    m2,m4 = (part(m,i).as_expr() for i in (2,4))
    z1,z3 = (part(z,i).as_expr() for i in (1,3))
    b = KERR+s.Rational(3,140)
    assert z1 == a+s.Rational(3,140) and NEW == KERR+b
    assert s.expand(m2+7*z1**2/45-13*(z1-b)/550) == 0
    # Jacobian det d(m,z)/d(tau,a) divided by tau^2.
    d0 = s.expand(2*m2-z1*m2.diff(a))
    d2 = s.expand(4*m4-z1*m4.diff(a)+2*m2*z3.diff(a)-3*z3*m2.diff(a))
    fold = -d2.subs(a,NEW)/d0.diff(a)
    assert d0 == s.Rational(13,550)*(a-NEW) and fold == n
    # The matched Kerr point lies on the bifurcation when m=m(0,z).
    # Extract the pure z^4 term by eliminating tau in favor of z.
    h4 = s.expand(m4+14*z1*z3/45-13*z3/550)
    r0 = m2+7*z1**2/45
    r2 = m4+14*z1*z3/45-h4.coeff(a,4)*z1**4
    assert s.simplify(-r2.subs(a,KERR)/r0.diff(a)) == k
    print('Charge fold and Kerr resonance reproduce both spectral bends.', flush=True)

if __name__ == '__main__':
    assert 2*AREA == KERR+NEW
    seed_inertia()
    k = tangent('Kerr', KERR, -B)
    n = tangent('new', NEW, B)
    spin_fold(k,n)
    s0 = tangent('area', AREA, -D)
    print('2 a2(area) - a2(Kerr) - a2(new) =',2*s0-k-n)
