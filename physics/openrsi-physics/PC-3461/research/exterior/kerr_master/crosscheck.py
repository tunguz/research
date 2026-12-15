"""Compare unprojected coordinate evolution with the orthonormal ADM reduction.

Only this optional post-computation audit reads the kerr_evans code.
"""
from pathlib import Path
import sys
import sympy as S
from derive import equations
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'kerr_evans'))
from reduce import x,y,a,D,omega2,lam,matching
from junction import terms,drop
from coeffs import data

def exact_transfer():
    # Track radical powers as formal variables and reduce at the end.
    X,B,U,O=S.symbols('X B U O')
    roots=(X,B,U,O)
    squares=(x,a,D,omega2)
    L=[O*U/(X*B),x/U,S.Integer(2),S.Integer(2)]
    vec=S.zeros(10,10)
    order=[1,4,7,3,6,0,2,5,8,9]
    pair=[(i,j) for i in range(4) for j in range(i,4)]
    for i,j in enumerate(order):
        k,m=pair[j]
        vec[i,j]=L[k]*L[m]
    N=X/(2*B)
    r=y/(2*x)
    d=x*y/D-r
    h=1+y/(2*a)-x*y/D
    f=2*X/B*O*D.subs(y,0)/D
    H=S.diag(h+d,2*d,2*r,h+r,d+r,2*h,h+r,d+r,2*r,2*r)
    H[0,1]=H[3,4]=H[6,7]=f
    H[5,0]=2*f
    ep=S.Matrix([0,1,1,0,0,-1,0,0,0,0])
    tr=S.Matrix([[0,1,2,0,0,-1,0,0,0,0]])
    rev=(S.eye(10)-ep*tr)/(2*N)
    def dx(A):
        T=y*A.diff(y)
        for v,w in zip(roots,squares):
            T+=v*y*w.diff(y)/(2*w)*A.diff(v)
        return T
    T=vec.row_join(S.zeros(10)).col_join((rev*(dx(vec)+H*vec)).row_join(rev*vec))
    params=[2*U/(x*X),2/X,lam*O*U/(y*B),N,-h/N,d/N,r/N,f/(2*N),h,d,f,r]
    args,raw=equations()
    R=raw.xreplace(dict(zip(args,params)))
    K=R[5:,5:]+S.zeros(10,1).col_join(N*ep/2)*R[0,5:]
    coeff=[sum(S.Rational(c,d)*y**n*lam**m for n,m,c,d in row) for row in data[:201]]
    M=S.eye(20)[10:,:].col_join(S.Matrix(10,20,coeff[1:])/coeff[0])
    diff=dx(T)+T*M-K*T
    for key,v in diff.todok().items():
        num=S.together(v).as_numer_denom()[0]
        poly=S.Poly(num,*roots)
        rem=sum(c*S.prod(t**(m%2)*w**(m//2) for m,t,w in zip(ex,roots,squares)) for ex,c in poly.terms())
        assert S.expand(rem)==0,key
    print("unprojected transfer agrees exactly for all y and lambda")

    J,F=matching()
    actual=S.Matrix(20,5,[sum(S.Rational(c,d)*lam**n for n,c,d in row) for row in terms])
    assert actual==J
    subs={t:S.sqrt(w.subs(y,1)) for t,w in zip(roots,squares)}
    subs[y]=1
    def at_one(A):
        return A.xreplace(subs).applyfunc(S.factor)
    W=at_one(T)
    G=at_one(R[5:,:5])
    C=at_one(R[:5,5:])
    A=W*J
    V=(G[5:10,:].inv()*A[5:10,:]).applyfunc(S.expand)
    assert (A-G*V).applyfunc(S.expand)==S.zeros(20,5)
    assert V.det()!=0
    assert (C*A).applyfunc(S.expand)==S.zeros(5)
    P=C*W[:,10:]
    assert P[:,drop].det()!=0
    assert (P-P[:,drop]*F[:,drop].inv()*F).applyfunc(S.expand)==S.zeros(5,10)
    print("junction gauge and constraint row spaces agree exactly")
    print("determinants",S.factor(V.det()),S.factor(P[:,drop].det()))


if __name__=="__main__":
    exact_transfer()
