"""Exact checks for the two constrained systems, including endpoint splittings."""
import sympy as sy
from derive import equations
from transfer import IN, OUT


def chart(data):
    A=sy.Matrix(data[0].astype(int))
    return A,A.inv()


def algebraic(args,R,selected):
    A,B=chart(selected)
    G=A[:5,:]*R[5:,:5]
    H=R[:5,5:]*B[:,5:10]
    p,l,z,N,k0,k1,kt,kb,a,d,b,r=args
    determinants=[sy.factor(Z.det()) for Z in (G,H)]
    if selected is OUT:
        assert determinants==[8*k0*l**4,288*k0*l**4]
        print("outer pivots",*determinants)
        return
    y=sy.Symbol('y',positive=True)
    s=sy.Rational(7,5)
    x=s+y
    c=s*s*(1+2*s)
    W=x+1+2*s
    U=x*x+c
    V=sy.sqrt(x/W)/2
    L=1+y/(2*W)-x*y/U
    params={l:2/sy.sqrt(x),p:2*sy.sqrt(U/x)/x,k0:-L/V,k1:(x*y/U-y/(2*x))/V,
            kt:y/(2*x*V),kb:2*sy.sqrt(2*s*(1+s)**2*c)/U}
    for sign,val in zip((-1,1),determinants):
        num,den=sy.fraction(sy.factor(sign*val.subs(params)))
        for expr in [num,den]:
            poly=sy.Poly(expr,y,z)
            assert all(a>0 for a in poly.coeffs())
    print("inner pivots have fixed opposite signs for all y,z>0 at s=7/5")


def transformed(A,B,R):
    return R[:5,5:]*B[:,5:], A*R[5:,:5], A*R[5:,5:]*B[:,5:]


def reduced(H,G,F):
    C=-H[:,:5].inv()*H[:,5:]
    E=C.col_join(sy.eye(10))
    X=-G[:5,:].inv()*F[:5,:]*E
    return (F[10:,:]*E+G[10:,:]*X).applyfunc(sy.expand)


def infinity(args,R):
    # t = 1/sqrt(x). The shift is rescaled by t, the momentum constraints
    # divided by t. All input constants are kept at leading order.
    t,w=sy.symbols("t w")
    subs=dict(zip(args,[2*t,2*t,w*t,sy.S.Half,-1,1,1,0,sy.S.Half,sy.S.Half,0,sy.S.Half]))
    H,G,F=transformed(*chart(OUT),R.subs(subs))
    H=sy.diag(1,1/t,1/t,1/t,1/t)*H
    G=G*sy.diag(1/t,1/t,1/t,1/t,1)
    H,G,F=[D.applyfunc(lambda a:sy.expand(a).subs(t,0)) for D in [H,G,F]]
    M=reduced(H,G,F)
    assert (M*M+2*M).applyfunc(sy.expand)==sy.zeros(10)
    assert M.trace()==-10
    minor=sy.factor(M[:5,5:].det())
    print("M_infty^2 = -2 M_infty, trace -10, upper right determinant",minor)
    return M


def horizon(args,R):
    p,l,z,N,k0,k1,kt,kb,a,d,b,r=args
    A,B=chart(IN)
    H,G,F=transformed(A,B,R)
    t=sy.Symbol("t")
    W=sy.diag(*([1]*5+[0]*5+[1/z]*5+[1/z**2]*5))
    V=sy.diag(*([1]*10+[z]*5))
    H=sy.diag(1/z**2,1/z,1/z,1/z,1/z)*H*V
    W[:5,:5]=sy.diag(1/z,1/z,1/z,1/z,1/z**2)
    G=W*G
    F=W*F*V
    def jet(D):
        D=D.applyfunc(lambda a:sy.expand(a.subs(z,1/t)))
        assert all(a.is_polynomial(t) for a in D)
        return D.subs(t,0),D.diff(t).subs(t,0)
    G0,G1=jet(G)
    H0,H1=jet(H)
    F0,F1=jet(F)
    L=sy.eye(5)
    principal=sy.zeros(10)
    principal[:5,5:]=2*N*L
    principal[5:,:5]=N/2*L
    assert reduced(H0,G0,F0)==principal
    # In t * W', first-order terms use only limiting radial parameters.
    C0=-H0[:,:5].inv()*H0[:,5:]
    E0=C0.col_join(sy.eye(10))
    E1=(-H0[:,:5].inv()*H1*E0).col_join(sy.zeros(10))
    X0=-G0[:5,:].inv()*F0[:5,:]*E0
    J=F1*E0+F0*E1+G1*X0
    X1=-G0[:5,:].inv()*J[:5,:]
    assert X0==sy.zeros(5,10)
    assert X1[[0,4],:].subs({k1:0,kt:0,d:0,r:0})==sy.zeros(2,10)
    M1=J[10:,:]+G0[10:,:]*X1
    # The extra term is d(log(1/z))/du on the bottom half.
    M1[5:,5:]+=L
    M1=M1.subs({a:1,k0:-1/N,b:2*N*kb,k1:0,kt:0,d:0,r:0}).applyfunc(sy.simplify)
    assert M1==sy.zeros(10),M1
    print("inner scaled operator = N*z*[[0,2I],[I/2,0]] + O(1/z)")


if __name__=="__main__":
    args,R=equations()
    for sel in (IN,OUT):
        algebraic(args,R,sel)
    infinity(args,R)
    horizon(args,R)
