"""Lift the closed response to a five-dimensional perturbation.

The solution has a deformed boundary metric. See response.md. This file
checks reconstruction of the twists, the remaining Einstein rows of
the reduction and the cancellations at the degenerate horizon.
"""
from functools import lru_cache
from response import sp,s,y,t,R,c,d,e,M,L,S,I,operators,closed_form,equal


def fac(A):
    return A.applyfunc(sp.factor) if isinstance(A,sp.MatrixBase) else sp.factor(A)


def diff(A):
    """d/dy along R(t(y))."""
    return fac(A.diff(y)+(y**3/(3*(y+c)**3)-R)*A.diff(R)/y)


@lru_cache(maxsize=1)
def solution():
    # We use dt_old = dt_scaled/(M a) on the Killing Gram matrix.
    # In this basis w and dw below are the twist potentials scaled as
    # covectors without any additional change of volume normalization.
    x = s+y
    B = y*y*(y+c)
    D = B/x
    Y = closed_form().subs(t,y/(y+c))
    X = fac(S.inv()*Y*S)
    w = sp.Matrix([-1/x,-x+d/x])
    gram = sp.Matrix([[(-x-1+M/x)/e,-1/x],[-1/x,x+d/x]])
    dl = fac(gram*(X[:2,:2]+X[:2,2:]*w.T))
    dw = fac(D*gram*X[:2,2:])
    dd = fac((w.T*X[:2,2:])[0]-X[2,2])
    Z = operators()[0].subs(t,y/(y+c))
    k1 = fac(-sp.trace(Z*Y)/(2*y))
    k = fac((2*B.diff(y)*k1+B*diff(k1)+6*x*dd)/(L-2))
    da = fac(-x*gram.inv()*(diff(dw)-(dd-k)*w.diff(y)+dl[:,1]/x)/(2*L))
    return gram,D,dl,dd,k,da,dw,k1,X


def check():
    gram,D,dl,dd,k,da,dw,k1,X = solution()
    x = s+y
    B = y*y*(y+c)
    equal([diff(k)-k1,dd-sp.trace(gram.inv()*dl)])
    equal(dl-dl.T)
    equal(2*D*gram*diff(da)+dw)
    # Base yy equation from the variation of the current and the warped sphere.
    Z = operators()[0].subs(t,y/(y+c))
    J = fac(y*(y+c)*S.inv()*Z*S)
    dJ = fac(B*diff(X)+J*X-X*J)
    equal([-diff(k1)-B.diff(y)*k1/B-sp.trace(J*dJ)/(2*B**2)-3*dd/D])
    print('PASS  twists, trace, mixed and radial Einstein equations')

    # R starts at y^3. Ensure no pole survives after inserting R=y^3 r0.
    r0 = sp.Symbol('r0')
    def at0(q):
        q = fac(q.subs(R,y**3*r0))
        if sp.denom(q).subs(y,0)==0:
            raise ArithmeticError(q)
        return sp.factor(q.subs(y,0))
    for value in [*dl,dd,k,*da]:
        at0(value)
    b = gram[1,1]
    chi = sp.Matrix([1,1/(x*x+d)])
    at0((2*dd-dl[1,1]/b)/y**2)
    at0((dl*chi)[1]/y**2)
    equal([at0(dd)+1,at0(dl[1,1]/b)+2,at0(k)+3*s/(5*s+2)])
    print('PASS  smooth ingoing coordinates, degenerate horizon and unit warp amplitude')

    # The leading source can also be read directly from the lifted Gram matrix.
    def infinity(q):
        lead = sp.limit(q,y,sp.oo)
        return sp.factor(lead.subs(R,sp.Rational(1,3)))
    for value in [*dl/x,dd,k,*da]:
        if sp.limit(value,y,sp.oo).has(sp.oo,-sp.oo,sp.zoo):
            raise ArithmeticError('unexpected growth')
    response = infinity(dl[0,1]/x)
    equal([response*e-3*s*(s+1)*(2*s+1)*c])
    # Compare q = g(T,psi)/b at fixed b, scaled time T.
    q = gram[0,1]/b
    dq = (dl[0,1]-q*dl[1,1])/b
    invariant = fac(dq-q.diff(y)*dl[1,1]/b.diff(y))
    equal([infinity(invariant)-response])
    print('PASS  fixed Hopf circumference yields the same boundary amplitude')
    print('PASS  response read directly from lifted time-fibre component')


if __name__=='__main__':
    check()
