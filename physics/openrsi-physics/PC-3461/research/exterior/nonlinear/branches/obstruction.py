"""Exact algebra for the finite-order frame-dragging obstruction.

See obstruction.md. All comparisons are in rational functions over QQ.
The formal radial series stop at degree 5 in t=r^(-2). The angular
calculation subsequently needs only four coefficients about a regular rod.
"""
import sympy as s
from functools import lru_cache

x,b,z,p,l,l1,l2,l3,l4,w,C,c3,c5,c6,c7=s.symbols(
    'x b z p l l1 l2 l3 l4 w C c3 c5 c6 c7')
q=1-x*x
a=C-3*b
e=b-C/2+z
f=b-C/2-z
N=5


def check(expr):
    diff=s.cancel(expr)
    if diff!=0:
        raise ArithmeticError(s.factor(diff))


@lru_cache(None)
def dx(g):
    """Formal angular derivative. l=(q b')' and z=(e-f)/2."""
    if not g:
        return s.S.Zero
    return s.cancel(s.diff(g,x)+s.diff(g,b)*p+s.diff(g,p)*(l+2*x*p)/q
                    +s.diff(g,z)*(-p+2*x*z/q)+s.diff(g,l)*l1
                    +s.diff(g,l1)*l2+s.diff(g,l2)*l3+s.diff(g,l3)*l4)


class S:
    """Short ordinary power series, with Euler derivative d."""
    def __init__(self,*coeff):
        self.c=list(map(s.sympify,coeff))+[s.S.Zero]*(1+N-len(coeff))
    def __getitem__(self,i):
        return self.c[i]
    def __setitem__(self,i,val):
        self.c[i]=s.cancel(val)
    def __neg__(self):
        return S(*(-u for u in self.c))
    def __add__(self,other):
        if not isinstance(other,S):
            other=S(other)
        return S(*(u+v for u,v in zip(self.c,other.c)))
    __radd__=__add__
    def __sub__(self,other):
        return self+(-other)
    def __rsub__(self,other):
        return -self+other
    def __mul__(self,other):
        if not isinstance(other,S):
            return S(*(u*other for u in self.c))
        return S(*(sum(self[j]*other[i-j] for j in range(i+1)) for i in range(N+1)))
    __rmul__=__mul__
    def square(self):
        return self*self
    def d(self):
        return S(*(i*g for i,g in enumerate(self.c)))
    def x(self):
        return S(*(dx(g) for g in self.c))
    def exp(self):
        check(self[0])
        r=S(1)
        for i in range(1,N+1):
            r[i]=sum(j*self[j]*r[i-j] for j in range(1,i+1))/i
        return r


def series(expr,t):
    return S(*(s.Poly(s.series(expr,t,0,N+1).removeO(),t).nth(j)
               for j in range(N+1)))


def radial():
    """Use FG trace, the three diagonal rows and the magnetic equation."""
    u=s.Symbol("t")
    t=S(0,1)
    dp=series(2*u/(4+u),u)
    dd=series(-2*u/(4-u),u)
    dk=(dp+3*dd)*s.Rational(1,2)
    iv=series(1/(1-u/4)**2,u)
    m=series((1-u/4)**5/(1+u/4),u)
    # Before imposing a+3b=C, obtain it from the second flux coefficient.
    # The angular flux vanishes this far since Z_0 and Z_1 are constant.
    a2,c4=s.symbols('a2 c4')
    y0=iv*S(1,0,-b)
    z0=y0.square()*(S(1)+c3*t*y0+c4*t.square()*y0.square())
    flux0=m*S(1,0,b-a2)*(z0.d()+2*z0)
    check(flux0[1]-3*c3)
    check(flux0[2].subs(c3,0)-4*c4+2*(a2+3*b))
    # w*t^2*U is W, y=t*Y=1/b_phys, and H=x/2+h
    A,B,E,F=(S(0,0,g) for g in (a,b,e,f))
    h,T=S(),S()
    # Through t^5 in all scaled diagonal and radial trace equations,
    # the electric term is universal because W=w*t^2*(1+t+O(t^2)).
    electric=S(0,0,0,0,4*w*w,8*w*w)
    check((series(((1-u/4)/(1+u/4))**2,u)*S(0,0,2*w,3*w).square()-electric)[5])

    def balance(g,lp):
        U=g.d()
        return (U.d()+(dk+T.d()-2)*U+T.d()*(lp-1)
                + t*iv*(-T).exp()*((T-E).exp()*q*g.x()).x())

    for j in range(3,6):
        D=(A.d(),B.d(),E.d(),F.d())
        # t^2 d^2/dt^2 of the log volume correction.
        L2=sum(v*(v+2*d) for v,d in zip(D,(dp,dd,dd,dd)))-2*electric
        T[j]=-L2[j]/(4*j*(j-1))
        den=j*(j-2)
        if j<5:
            # In the H equation the only needed E+F terms are fixed by T.
            Rh=(h.d().d()+(dk+(T+B-F).d()-2)*h.d()
                +t*q*iv*(F-B-T).exp()*((A+2*B-T).exp()*(h.x()+s.S.Half)).x())
            h[j]=-Rh[j]/den

        # The radial magnetic derivative squared starts at t^6.
        magnetic=t*iv*((A+2*B-2*T).exp()*(2*h.x()+1).square()-1)
        A[j]=(electric-balance(A,dp))[j]/den
        B[j]=(magnetic-electric-balance(B,dd))[j]/den
        if j==3:
            sphere=t*iv*((-E).exp()*((T-E).x()*(-2*x)-2)+2)
            F[j]=(-magnetic-sphere-balance(F,dd))[j]/den
            E[j]=2*T[j]-A[j]-B[j]-F[j]
        if j==4:
            # Only the sum is needed in the next radial trace,
            # since both background spatial log derivatives are dd.
            E[j]=2*T[j]-A[j]-B[j]
        if j<=4:
            check(balance(A,dp)[j]-electric[j])
            check(balance(B,dd)[j]-magnetic[j]+electric[j])

    # Use dW wedge db_phys=O(t^6) in the form W=W(y)+O(t^8).
    Y=iv*(-B).exp()
    Y2=Y.square()
    Y4=Y2.square()
    U=Y2+t*Y2*Y*c3+t.square()*Y4*(C/2)
    U=U+t*t*t*Y4*Y*c5+t.square().square()*Y4*Y2*(c6+t*Y*c7)
    D=T+B-A
    def Wflux(i):
        radial=(m*D.exp()*(U.d()+2*U))[i]
        angular=(m*iv*((D-E).exp()*q*U.x()).x())[i-1]
        return s.cancel(radial+angular/i)
    check(Wflux(1)-3*c3)
    U[1]=U[1].subs(c3,0)
    # Set c3=0 also in higher coefficients.
    for i in range(2,6):
        U[i]=U[i].subs(c3,0)
    check(Wflux(2))
    check(Wflux(3)-5*c5)
    for i in range(3,6):
        U[i]=U[i].subs(c5,0)
    g4=Wflux(4)
    g5=Wflux(5)
    check(g4-(-3*C*C-40*C*b+36*c6-6*l+20*w*w+4*z*z)/6)
    dl=dx((2*z*z-20*C*b)/3)
    g5=s.cancel(g5.subs({l1:dl,l2:dx(dl)}))
    check(45*g5-(-135*C*C+540*c6+315*c7+180*w*w
                 -360*C*b+(32*C+48*b+4*z-18)*l-52*q*p*p-24*x*p*z
                 -36*z*z+64*z*z/q))
    d,Mass=s.symbols("d Mass")
    for value in (g4,g5):
        check(value.subs({b:(Mass+3*d)/4,C:2*d,w**2:Mass*d,
                          c6:2*d*d,c7:0,p:0,l:0,z:0}))
    print('PASS  angular compatibility equations and homogeneous Kerr limit')
    return g4,g5


def rod(g5):
    """Check that a nonzero b'(1) contradicts the regular Taylor equations."""
    B=[b,p]
    Z=[s.S.Zero]
    for i in range(1,5):
        Z.append(s.expand(-B[i]*i/(i+1)-(Z[-1]+B[i-1]*(i-1)/(i+1))/2))
        zz=sum(Z[k]*Z[i-k] for k in range(i+1))
        B.append(s.expand(((20*C/3-i*(i+1))*B[i]-2*zz/3)/(2*(i+1)**2)))
    v=s.Symbol('v')
    b0=sum(t*v**i for i,t in enumerate(B))
    z0=sum(t*v**i for i,t in enumerate(Z))
    q0=-v*(2+v)
    p0=b0.diff(v)
    # Clear the apparent pole before expanding. q(1+v) vanishes to order one.
    F=s.cancel(q*45*g5).expand()
    replacements={x:1+v,b:b0,z:z0,p:p0,l:(q0*p0).diff(v)}
    # Remove the constant value of 45*g5, a multiple of q in the product.
    raw=s.Poly(F.xreplace(replacements).expand(),v)
    eqs=[s.cancel((raw.nth(2)-raw.nth(1)/2)/p)]
    eqs.extend(s.cancel(raw.nth(i)/p) for i in range(3,6))
    # Independently check the hand elimination in the text. Undo the
    # multiplication by q=-2v-v^2 to read off the four Taylor coefficients.
    coeff=[-eqs[0]/2]
    for r in eqs[1:]:
        coeff.append(-(r+coeff[-1])/2)
    d=s.Symbol('d')
    coeff=[r.subs(b,d-2*C/3-s.Rational(3,4)) for r in coeff]
    check(coeff[0]-16*(p-20*C*d))
    coeff=[r.subs(p,20*C*d)/(C*d) for r in coeff]
    check(coeff[1]-80*(-25*C+6*d-24)/3)
    coeff=[r.subs(d,25*C/6+4) for r in coeff]
    first=10250*C**2+7560*C-459
    second=337250*C**3+113475*C**2-144045*C+6561
    check(coeff[2]-40*first/81)
    check(coeff[3]-10*second/243)
    check(s.gcd(first,second,C,modulus=7)-1)
    basis=s.groebner(eqs,p,b,C,domain=s.QQ,order='grevlex')
    check(basis.reduce(p)[1])
    print('PASS  four rod equations force b\'(1)=0')
    print('      reduced basis',list(basis))


def gram():
    """First-order matrix currents with no expansion or V=0 restriction."""
    names=s.symbols("n B F H W V")
    n,B,F,H,W,V=names
    tangents=s.symbols("dn dB dF dH dW dV")
    dn,dB,dF,dH,dW,dV=tangents
    eta=s.Matrix([[1,0,0],[W+H*V,1,H],[V,0,1]])
    G=eta.T*s.diag(-n,B,F)*eta
    dG=sum((u*G.diff(v) for u,v in zip(tangents,names)),s.zeros(3))
    J=(G.inv()*dG).applyfunc(s.cancel)
    Y=B*(dW+H*dV)/n
    Z=F*dV/n
    M=B*dH/F
    check(J[0,1]+Y)
    check(J[0,2]+H*Y+Z)
    check(J[2,1]-M-V*Y)
    check(J[0,0]-dn/n+(W+H*V)*Y+V*Z)
    check(J[1,1]-dB/B+H*M-W*Y)
    check(J[2,2]-dF/F-H*M-V*(H*Y+Z))
    check((J*J).trace()-(dn/n)**2-(dB/B)**2-(dF/F)**2
          -2*M*dH+2*Y*(dW+H*dV)+2*Z*dV)
    print('PASS  Gram currents and radial trace identity')


if __name__=='__main__':
    gram()
    r4,r5=radial()
    rod(r5)
