"""Cross-check the exact reductions by integral examples and broken signs."""
import pytest
import sympy as s
import algebra as alg


def test_complete_groups():
    data=alg.run()
    assert data['status']=='PASS_EXACT_IDENTITIES' and data['count']==96
    assert list(map(len,data['groups'].values()))==[9,14,5,10,10,3,13,32]


def test_arithmetic_guard():
    eq=alg.Checks()
    x=s.symbols('x')
    eq('x',(x*x-1)/(x-1),1+x)
    with pytest.raises(ValueError):
        eq('x',0)
    with pytest.raises(TypeError):
        eq('floating', x*s.Float('0.5'),x/2)
    with pytest.raises(TypeError):
        eq('irrational-in-x',s.sin(x),s.sin(x))


def test_wrong_normalisation_sign():
    y,n,F,G,A,B,q=s.symbols('y n F G A B q')
    jets={F:G,A:n*F*q,B:-n*(1-F)*q}
    eq=alg.Checks()
    eq('right',alg.deriv(4*((F-1)*A-F*B),jets),4*G*(A-B))
    with pytest.raises(ArithmeticError):
        eq('wrong',alg.deriv(4*((F-1)*A+F*B),jets),4*G*(A-B))


def test_missing_background_velocity():
    # Replacing the background multiplier by the endpoint multiplier
    # would leave a product of the two differences.
    b,db,w,dw=s.symbols('b db w dw')
    eq=alg.Checks()
    eq('right',(b+db)*(w+dw)-b*w-(b+db)*dw,db*w)
    with pytest.raises(ArithmeticError):
        eq('wrong',(b+db)*(w+dw)-b*w-(b+db)*dw,db*(w+dw))


def test_first_variation_integrals_and_trace():
    # For the kernel identities n and the positive unit-mass G may be chosen
    # independently. The example vanishes at the axis to keep Q polynomial.
    y,z=s.symbols('y z')
    eq=alg.Checks()
    def left(expr):
        return s.integrate(expr.subs(y,z),(z,0,y)).expand()
    def right(expr):
        return s.integrate(expr.subs(y,z),(z,y,1)).expand()
    G=(1+3*y*y)/2
    F=left(G)
    n=y+y*y
    w=2*n+y*n.diff(y)
    b=s.cancel(F/y)
    S=s.cancel(b.diff(y)/y)
    L=n*F
    M=n*(1-F)
    P=left(s.cancel(L/y))
    Q=right(s.cancel(M/y))
    a=s.cancel(4*(n*G-(w-n)*(1-F)/y))
    d=-4*(n*G+(w-n)*b)
    u=1+7*y-9*y*y+2*y**5
    avg=s.cancel(left(u)/y)
    q=u-avg
    dlog=4*left(n*q)
    dG=G*(dlog-left(G*dlog).subs(y,1))
    A=left(L*q)
    B=right(M*q)
    eq('normalised',dG,4*G*(A-B))
    eq('mass',left(dG).subs(y,1))
    eq('velocity',left(dG),4*((F-1)*A-F*B))
    kl=a*(L.subs(y,z)+P.subs(y,z)-P)-d*Q-S
    kr=d*(M-Q).subs(y,z)
    def integrated_rows(first,second):
        return s.integrate(first,(z,0,y))+s.integrate(second,(z,y,1))
    eq('operator',integrated_rows(kl*u.subs(y,z),kr*u.subs(y,z)),
       a*A+d*B-y*S*avg)
    eq('constant',integrated_rows(kl,kr),-y*S)
    eq('row',integrated_rows(kl**2,kr**2),
       a*a*left(L**2)+d*d*right(M**2)+y*S**2+2*y*d*S*Q)
    m0=left(d)
    m1=left(d*L-n*b*m0)
    direct=2*s.integrate(kl*kr.xreplace({y:z,z:y}),(z,0,y),(y,0,1))
    short=2*s.integrate((M-Q)*(a*m1-(d*Q+S)*m0),(y,0,1))
    eq('trace',direct,short)
    gram=s.integrate((kl+kr.xreplace({y:z,z:y}))**2,(z,0,y))
    dm=s.cancel(m0/y)
    mix=left(n*b*y*(d-dm))
    g=M-Q
    cov=a*a*left(L**2)+g*g*(left(d**2)-y*dm**2)+y*(dm*g-d*Q-S)**2+2*a*g*mix
    eq('centered',gram,cov)
    eq('cross_term',mix,m1)
    with pytest.raises(ArithmeticError):
        eq('missing factor',direct,short/2)


def test_initial_primitive_radius():
    y,z=s.symbols('y z')
    eq=alg.Checks()
    eq('variance',s.integrate((y-z)**2/2,(z,0,1),(y,0,1)),s.Rational(1,12))
    eq('sup',s.integrate(y-z,(z,0,y))+s.integrate(z-y,(z,y,1)),
       s.Rational(1,2)-y*(1-y))
    eq('zero jet',s.integrate((y*y-z*z)**2/8,(z,0,1),(y,0,1)),s.Rational(1,45))
    eq('improved sup',s.integrate((y*y-z*z)/2,(z,0,y))+s.integrate((z*z-y*y)/2,(z,y,1)),
       s.Rational(1,3)-(1-y)*(4*y*y+y+1)/6)


def test_curvature_drive_signs():
    # A nonconstant analytic profile with exact g and an elementary lapse.
    y=s.symbols('y')
    n=1/s.sqrt(1+y*y)
    w=2*n+y*n.diff(y)
    G=3*(1+y*y)/4
    b=(3+y*y)/4
    S=b.diff(y)/y
    p,m=w.diff(y),n.diff(y)
    drive=(3*b.diff(y,2)*p+
           (2*b.diff(y,2)*w+alg.reaction(y,n,G,b.diff(y)).diff(y)).diff(y))
    P=(16*n*n*p+20*n*m*w-48*n*n*m+20*y*y*n**4*m+
       20*y*n**4*w-24*y*n**5+8*y**3*n**7)
    alt=G*P+S*(12*m-13*p)+S.diff(y)*(12*n-7*w)
    assert s.simplify(drive-alt)==0
    assert s.simplify(drive-alt+G*8*y**3*n**7)!=0
