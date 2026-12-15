"""Recover the first logarithm directly from the boundary, with no bulk expansion."""
from source_check import (sp, s, e, L, q, u, B, J, K, C, A, h, T, M, F, Y, Z, D, equal)

def cancel(a):
    return a.applyfunc(sp.cancel) if isinstance(a,sp.MatrixBase) else sp.cancel(a)


def check(n):
    # Time basis T = sqrt(e) t, then psi,phi,mu. The metric is block diagonal
    # between the Killing directions and meridian. The only derivatives are
    # angular. Keep a formal pair of infinitesimals (source strength, FG radius).
    val=sp.Rational((n+1)*(n+6),10)
    P=sp.legendre(n+3,u)
    Q=P.diff(u)
    def ev(z): return cancel(z.subs(s,val))
    def metric(a,b,d,f,g,k,l):
        # Coefficients tt, t eta, eta eta, t v, eta v, and both base diagonals.
        m=sp.Matrix([[a/e,b/e,-f*q*Q/e,0],
                     [b/e,d,-g*q*Q,0],
                     [-f*q*Q/e,-g*q*Q,k*q/4,0],
                     [0,0,0,l/(4*q)]])
        E=sp.eye(4)
        E[1,2]=u/2
        return ev(E.T*m*E)
    G=metric(-1,0,1,0,0,1,1)
    g=metric(B*P,J*P,B*P,-A,C,K*P,K*P)
    H=ev(h*metric(T*P,M*P,F*P,Y,Z,D*P+u*Q,(D+L)*P-u*Q))
    I=sp.eye(4)
    def ric(coeff):
        # Formal products truncate the square of either infinitesimal.
        # coeff = [G, g, G2, g2], mask convention 1=source, 2=radial.
        N=len(coeff)
        def mul(U,V,k):
            return sum((U[i]*V[k^i] for i in range(k+1) if i&k==i),
                       sp.zeros(4))
        inv=[cancel(G.inv())]
        for i in range(1,N):
            z=sum((inv[j]*coeff[i^j] for j in range(i) if j&i==j),sp.zeros(4))
            inv.append(cancel(-z*inv[0]))
        diff=[v.diff(u) for v in coeff]
        current=[cancel(mul(inv,diff,i)) for i in range(N)]
        # G3 = Killing Gram matrix and a dmu^2 the meridional metric.
        # J=G3^-1 G3', m=a'/(2a). Ric^K_K=-(J'+(tr J/2-m)J)/(2a).
        m=[v[3,3]/2 for v in current]
        for v in current:
            v[3,3]=0
        t=[sp.trace(v) for v in current]
        pref=[(t[i]/2-m[i])*I for i in range(N)]
        rows=[]
        for i in range(N):
            z=current[i].diff(u)+mul(pref,current,i)
            z[3,3]=t[i].diff(u)+sp.trace(mul(current,current,i))/2
            z[3,3]-=sum(m[j]*t[i^j] for j in range(i+1) if j&i==j)
            rows.append(cancel(z))
        return [cancel(mul([-v[3,3]*I/2 for v in inv],rows,i)) for i in range(N)]
    R,dR=ric([G,g])
    equal(R-sp.diag(0,2,2,2))
    def shape(r):
        return cancel(-r/2+sp.trace(r)*I/12)
    a,b=shape(R),shape(dR)
    _,_,X,dX=ric([G,g,cancel(G*a),cancel(g*a+G*b)])
    equal(X-sp.trace(a*a)*I/2-sp.trace(a)*a)
    # Tangential Einstein row through rho with the radial trace equation.
    Z4=dX-sp.trace(a*b)*I-sp.trace(b)*a-sp.trace(a)*b
    equal(cancel(G*Z4/4-H))
    m=cancel(G.inv()*H)
    # Only the meridional divergence can survive the Killing symmetries.
    Jmu=cancel(G.inv()*G.diff(u))
    div=m[3,3].diff(u)+(sp.trace(Jmu)*m[3,3]-sp.trace(Jmu*m))/2
    equal([sp.trace(m),div])
    # The log trace and mean square provide second-order consistency checks.
    tr=cancel(sp.trace(m*m))
    p=ev(h*h*2*(5*s+3)*(9*s+5)/(2*n+7))
    equal([sp.integrate(tr,(u,-1,1))/2-p])
    print("PASS  n =",n,"  boundary Ricci calculation and average log square")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check(0)
    check(1)
