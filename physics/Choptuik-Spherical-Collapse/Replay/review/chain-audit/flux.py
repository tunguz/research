"""Exact symbolic consistency checks for the PDE implications in global.md."""
from sympy import symbols, cancel, diff, log, Rational as F


def zero(expr,label):
    residual=cancel(expr)
    if residual!=0:raise ArithmeticError(label,residual)


def along(table):
    def derivative(expr):
        return sum(diff(expr,z)*v for z,v in table.items())
    return derivative


def rectangles():
    # Do not set L or E to zero before differentiating.
    r,m,nu,c,z,h,L,E=symbols('r m nu kappa zeta theta L E')
    d=1-2*m/r
    u=along({r:nu,m:d*z*z/nu,c:2*c*z*z/(r*nu),h:-c*d*z/r})
    v=along({r:c*d+L,m:h*h/c+E,nu:2*c*nu*m/r**2,z:-nu*h/r})
    zero(v(nu)-u(c*d),'radial constraint')
    zero(v(u(m))-u(h**2/c)-2*z*z*(m*L/r-E)/(r*nu),'null mass constraint')
    zero((v(z/r)-u(h/r)).subs(L,0),'scalar compatibility')
    # No cancellation requiring d != 0 for these three tests.
    zero((v(-d/(4*nu))-h*h/(2*c*nu*r)).subs({L:0,E:0}),'outgoing Raychaudhuri')
    # s increases toward the past on the earlier end.
    a,b=symbols('a lambda')
    H=2*a*b*m/(r*r*d)
    ds=along({r:a,m:E+d*z*z/a,b:H,h:-b*z/r})
    dv=along({r:b,m:d*h*h/b,a:H,z:-a*h/r})
    zero(ds(dv(m))-dv(d*z*z/a)+2*h*h*E/(r*b),'past quadrant mass')


def cylinder():
    # Use dimensionless derivatives radial=x d_x|u, dot=(x/b)d_u|x,
    # ell=radial-dot. P and W are evaluated before differentiation.
    k,q,Q,Z=symbols('k q Q Z')
    W=q-Z
    P=Q+k*q
    d=1/(1+k)
    Y=q*q-log(d)/2
    radial=along({q:Q-q,k:(1+k)*(2*q*q-k)})
    dot=along({q:P-W,k:2*(1+k)*(q*q-Z*Z)})
    source=2*k*Q+2*(1+k)*q**3-3*k*q
    ell=along({Q:Q-source,q:radial(q)-dot(q),k:radial(k)-dot(k)})
    A=2*(1+k)*q*(q+Z)-k
    zero(ell(k)-(1+k)*(2*Z**2-k),'incoming metric')
    zero(ell(q)+(1+k)*q-W,'incoming scalar')
    zero(ell(P)-(1-2*k)*P+A*W,'incoming P')
    zero(dot(Y)-2*q*P+W*W,'energy')
    # Divergence equation multiplied by x^3/b. Substitute m=x(1-d)/2.
    lhs=dot(d*q*q)+dot(d)/2-radial(d*q*q)-(k-2)*d*q*q
    zero(lhs-d*((q+Z)**2+2*q*q*Z*Z),'virial')
    G=-k*q*q-(k-log(1+k))/4
    zero(k*q*P+ell(q*P)-dot(G)-W*P+k*W**2/2,'total projection')
    y=symbols('boundary_part')
    delta=q-y
    # y=q1/(a_b x), hence y_ell=-(1+k)y. Divide by a_b.
    zero(k*delta*P+ell(delta*P)+(1+k)*y*P-W*P+2*k*delta*P+delta*A*W,'remainder')
    # Outgoing derivative of W=(x/b) psi_u, using q=x psi_x.
    zero((1-k)*W+dot(q)-P+k*W,'outgoing W')


def contact():
    # Check all divisions by the vanishing contact factors symbolically.
    from sympy import Poly
    z,n,w,M,k,p=symbols('z n w M k p')
    f=z**10
    B=F(2,3)*(z**4-f)
    q=z**4*n+B*w+(1-z**4-B)*p
    def force(t,y,v):return (2*t-1)*y+2*(1+t)*v**3-3*t*v
    def bounds(i):
        c=F(i,4)
        D=1+k+(c-k)*z**(4+i)
        return D,(1+c)*(1+k)/D-1,z**(4-i)*D/(1+c)
    for i in (0,1):
        D,K,_=bounds(i)
        # k_x=(1+k)(2q^2-k), X_x=(k-1)X at constant 2q^2=i/4.
        X=bounds(i)[2]
        zero(-z*diff(K,z)/4-(1+K)*(F(i,4)-K),'metric barrier')
        zero(-z*diff(X,z)/4-(K-1)*X,'speed barrier')
        for j in (0,1):
            X=bounds(j)[2]
            H=X*force(K,f*w+(1-f)*M,q)-f*(force(k,w,n)+F(5,2)*(1-X)*(M-w))
            Poly(cancel(D*H/((1-z)*z**(4-j))),z,n,w,M,k,p,domain='QQ')


if __name__=='__main__':
    rectangles()
    cylinder()
    contact()
    print('PASS_SYMBOLIC_IDENTITIES')
