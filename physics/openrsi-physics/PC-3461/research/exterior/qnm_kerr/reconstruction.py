"""Independent pointwise check of all reconstructed five-dimensional Einstein rows."""
import sympy as p
from functools import lru_cache


def direct(s,x,mu,omega,shift=0):
    """Exact pointwise jet test. The three integration constants are arbitrary."""
    d=s*s*(1+2*s)
    e=2*s*(1+s)**2*d
    b=x+d/x
    phi=x*p.sqrt(b)
    gauge=lambda t:-8*d/(3*(3*t*t+d))
    B=lambda t:(t-s)**2*(t+1+2*s)
    H=lambda t:1/(2*p.sqrt(t+d/t))
    f=lambda t:4*B(t)/t
    C=lambda t:-p.sqrt(e)/(t*t+d)
    W=4*(9*x**4+18*d*x*x+(16*s**6+88*s**5+88*s**4+24*s**3)*x-3*d*d)/(3*x*x+d)**2
    a=-(p.I*omega)
    S,Sx,L,J=p.symbols('S U L J')
    r=p.Symbol('r')
    def dx(fn,n=1):
        return fn(r).diff(r,n).subs(r,x)
    Sxx=(W*S-2*dx(B)*Sx-a*(2*phi*Sx+dx(lambda t:t*p.sqrt(t+d/t))*S))/(2*B(x))+shift
    Lx=gauge(x)*Sx
    Lxx=gauge(x)*Sxx+dx(gauge)*Sx
    Jx=dx(C)*(L-4*S/3)
    Jxx=dx(C,2)*(L-4*S/3)+dx(C)*(Lx-4*Sx/3)
    # Metric and its variation as polynomials in base-coordinate increments.
    X,A,T,P=p.symbols("X A T P")
    zz=x+X
    m=mu+A
    D=p.Matrix([C(zz),0,0,1,m/2])
    dv=p.Matrix([1,0,0,0,0])
    g2=p.zeros(5)
    g2[0,0]=-H(zz)**2*f(zz)
    g2[0,1]=g2[1,0]=H(zz)
    sphere=p.diag(0,0,1/(1-m*m),0,1-m*m)*zz/4
    fiber=D*D.T*(zz+d/zz)
    g=g2+sphere+fiber
    # S and L change only in v and x.
    js=(S+X*Sx+X**2*Sxx/2)
    jL=(L+X*Lx+X**2*Lxx/2)
    jJ=(J+X*Jx+X**2*Jxx/2)
    pert=p.zeros(5)
    pert[0,0]=g2[0,0]*(2*jL-gauge(zz)*js)
    pert[0,1]=pert[1,0]=g2[0,1]*jL
    pert+=(4*fiber-2*sphere)*js/3+(dv*D.T+D*dv.T)*(zz+d/zz)*jJ
    pert*=1+T*a+T*T*a*a/2
    ric=equations(g,pert,T,X,A,P,P)
    inds=range(5)
    for v in (0,1):
        rows=[ric(i,j,v) for i in inds for j in range(i,5)]
        if not shift or not v:
            assert not any(rows),rows
        else:
            assert any(rows)
    print('PASS  15 equations at',s,x,mu,omega, 'negative control' if shift else '',flush=True)


def equations(g,pert,T,X,A,P,Q):
    def jets(M):
        def val(N):
            return N.subs({T:0,X:0,A:0,P:0,Q:0})
        d0=[M.diff(z) for z in (T,X,A,P,Q)]
        return val(M),list(map(val,d0)),[[val(d.diff(z)) for z in (T,X,A,P,Q)] for d in d0]
    g,dg,ddg=jets(g)
    h,dh,ddh=jets(pert)
    I=g.inv()
    dI=-I*h*I
    inds=range(5)
    @lru_cache(None)
    def lo(k,i,j,var=0,y=-1):
        q=([dg,dh][var] if y<0 else [ddg,ddh][var][y])
        return (q[i][k,j]+q[j][k,i]-q[k][i,j])/2
    @lru_cache(None)
    def ga(k,i,j,var=0,y=-1):
        if y<0:
            return p.expand(sum(I[k,l]*lo(l,i,j,var)+var*dI[k,l]*lo(l,i,j) for l in inds))
        def term(l,v):
            return lo(l,i,j,v,y)-sum(dg[y][l,z]*ga(z,i,j,v)+v*dh[y][l,z]*ga(z,i,j) for z in inds)
        return p.expand(sum(I[k,l]*term(l,var)+var*dI[k,l]*term(l,0) for l in inds))
    def ric(i,j,v):
        out=4*[g,h][v][i,j]
        out+=sum(ga(k,i,j,v,k)-ga(k,i,k,v,j) for k in inds)
        out+=sum(ga(k,k,m,a)*ga(m,i,j,v-a)-ga(k,j,m,a)*ga(m,i,k,v-a)
                 for k in inds for m in inds for a in range(v+1))
        return p.simplify(p.expand(out))
    return ric


if __name__=='__main__':
    s,x,m=p.Rational(7,5),p.Integer(3),p.Rational(1,3)
    direct(s,x,m,3-2*p.I)
    direct(s,x,m,3-2*p.I,1)
    direct(p.Rational(3,5),p.Rational(5,4),-p.Rational(2,5),5+3*p.I)
