"""Computer-assisted contraction for the even branch witnesses W'(0) = -6 or 4."""
from flint import arb, arb_poly as poly, arb_mat as mat, ctx
from audit_bound import HERE, polynomials

if not __debug__:
    raise RuntimeError("Interval checks require Python assertions. Disable -O.")

X=poly([0,1])
Z=poly([])

def profile(tau):
    assert tau in (-6,4)
    if tau==-6:
        return polynomials('n1_-6_N64')
    return polynomials('n1_4_N80',HERE/'fourier_profiles.json')


def multiplier(b):
    # Even polynomial approximating B(0)/B, with fixed dyadic coefficients.
    c=[arb(1)]
    for j in range(1,19):
        a=-sum(b[i]*c[j-i] for i in range(1,j+1))/b[0] if j%2==0 else arb(0)
        c.append(a.mid())
    return poly(c)


def twice(p):
    return p.integral().integral()


def delta_q(p):
    f=6*twice(p)
    return f-f(1)


def equations(G,W,L):
    Q=delta_q(G)+1-X*X
    A=G-twice(G*W).integral()
    B=L*(Q*W.derivative().derivative()+4*Q.derivative()*W.derivative()+(28*G-6)*W)
    A=A-G[0]+B[1]+X*X*(W[1]*Q[0]/20)
    return A+B-B[1]*X


def linear(G,W,L,H,U,v=0):
    D=delta_q(H)+v
    Q=delta_q(G)+1-X*X
    A=H-twice(H*W+G*U).integral()
    B=L*(D*W.derivative().derivative()+4*D.derivative()*W.derivative()+28*H*W
         + Q*U.derivative().derivative()+4*Q.derivative()*U.derivative()+(28*G-6)*U)
    A=A-H[0]+B[1]+X*X*(W[1]*D[0]/20)
    return A+B-B[1]*X


def finite(G,W,L,idx):
    cols=[]
    for j in idx:
        h=X**j
        y=linear(G,W,L,Z,h) if j%2 else linear(G,W,L,h,Z)
        cols.append([y[i] for i in idx])
    return mat(cols).transpose()


def initialize(idx,L,init,tau):
    v=[init[0][i].mid() if i<24 and not i%2 else arb(0) for i in idx]
    def make(parity):
        return poly([t if j%2==parity else 0 for j,t in
                     enumerate(v[:1]+[arb(tau)]+v[1:])])
    for _ in range(5):
        G,W=make(0),make(1)
        F=equations(G,W,L)
        d=finite(G,W,L,idx).solve(mat([[F[j]] for j in idx]))
        v=[(a-d[i,0]).mid() for i,a in enumerate(v)]
    return make(0),make(1)


def norm(p,r):
    return sum(abs(p[i])*r**i for i in range(p.length()))


def certify(tau=-6, N=101):
    ctx.prec=224
    assert N%2
    idx=[i for i in range(N+1) if i!=1]
    r=arb('1.16')
    s=arb('.001')
    radius=arb('1e-14')
    init,_=profile(tau)
    L=multiplier(init[3])
    G,W=initialize(idx,L,init,tau)
    Q=delta_q(G)+1-X*X
    b=Q[0]
    assert b>0
    F=equations(G,W,L)
    A=finite(G,W,L,idx).inv()
    # Low rows of inverse times residual, external columns and nonlinear bounds.
    V=linear(G,W,L,Z,Z,1)
    U=linear(G,W,L,Z,X**(N+2))
    low=A*mat([[F[i],V[i],U[i]] for i in idx])
    def scale(i):
        return r**i if i%2 else r**i/s
    def extend(i):
        return s*6*r**(-i)/((i+1)*(i+2))/(1-1/r)
    ln=norm(L,r)
    def hessian(i):
        if i==2:
            return arb(0)
        if i%2==0 and i:
            return 2*s*r**3*(i+1)/(i*(i-1)*(i-2))
        k=i or 1
        return 2*s*ln*(6*(1+r**2)*(k+2)**2/r**2 + 24*(k+2)**2 + 28*(k+1))
    def nonlinear(i):
        return hessian(i)/r**(i or 1)
    absA=mat([[abs(A[i,j]) for j in range(N)] for i in range(N)])
    nb=absA*mat([[nonlinear(i)] for i in idx])
    errors=[scale(j)*abs(low[i,0]) for i,j in enumerate(idx)]
    low_lin=[scale(j)*(abs(low[i,1])*extend(N+1)+abs(low[i,2])*r**(-N-2)) for i,j in enumerate(idx)]
    low_nl=[scale(j)*nb[i,0]*radius for i,j in enumerate(idx)]
    for j in range(N+1,F.length()):
        den=b*j*(j+7) if j%2 else 1
        errors.append(scale(j)*abs(F[j])/den)
    gn,wn=norm(G,r),norm(W,r)
    wp,wpp=norm(W.derivative(),r),norm(W.derivative().derivative(),r)
    T=L*Q-b*(1-X*X)
    D=4*L*Q.derivative()+8*b*X
    M=L*(28*G-6)
    tlg=r**3*(wn+gn/s)/(N-1)**3
    tlw=1/r**2+(norm(T,r)/r**2+norm(D,r)/(r*N)+norm(M,r)/N**2
        +s*ln*(6*(1+r**2)*wpp+24*r*wp+28*wn)/N**2)/b
    tng=radius*hessian(N+1)/s
    tnw=radius*hessian(N)/b/N**2
    def peak(values):
        return max(v.upper() for v in values)
    assert peak(errors)<arb('1e-16')
    assert peak(low_lin)+peak(low_nl)<arb('.75')
    assert tlg+tng<arb('.01') and tlw+tnw<arb('.81')
    assert arb('1e-16')+arb('.81')*radius < radius
    print('residual',peak(errors),'low linear',peak(low_lin),'low nonlinear',peak(low_nl))
    print('tail G',tlg,tng,'tail W',tlw,tnw)
    return enclose(G,W,Q,s,r,radius,tau)


class Tube:
    """Polynomial plus a uniform absolute error on [-1,1]."""
    def __init__(self, p, err=0):
        self.p, self.err = p, err
    def lift(self,a):
        return a if isinstance(a, Tube) else Tube(poly([a]))
    def __add__(self,a):
        a=self.lift(a)
        return Tube(self.p+a.p,self.err+a.err)
    __radd__=__add__
    def __neg__(self):
        return Tube(-self.p,self.err)
    def __sub__(self,a):
        return self+-self.lift(a)
    def __rsub__(self,a):
        return -self+a
    def __mul__(self,a):
        a=self.lift(a)
        err=self.err*norm(a.p,1)+a.err*norm(self.p,1)+self.err*a.err
        return Tube(self.p*a.p,err)
    __rmul__=__mul__
    def pieces(self):
        return [self.p(poly([arb(i)/16,arb(1)/16])) for i in range(-15,16,2)]
    def size(self):
        return max(norm(q,1).upper() for q in self.pieces())+self.err
    def lower(self):
        return min((q[0]-norm(q-q[0],1)).lower() for q in self.pieces())-self.err
    def right(self):
        return self.p(1)+arb(0,self.err)


def enclose(G,W,Q,s,r,radius,tau):
    from math import factorial
    # The exact series differs in coefficient j by at most s*radius/r^j.
    errs=[s*radius*factorial(k)/(1-1/r)**(k+1) for k in range(4)]
    g,g1,g2,g3=tuple(Tube(p,e) for p,e in zip(
        (G,G.derivative(),G.derivative().derivative(),G.derivative().derivative().derivative()),errs))
    q=Tube(Q,6*errs[0])
    q1=Tube(Q.derivative(),6*errs[0])
    q2=6*g-2
    # Exact division of the nominal Q by 1-x^2 via descending coefficients.
    B=poly([sum(-Q[k] for k in range(i+2,Q.length(),2)) for i in range(Q.length()-2)])
    b,b1=Tube(B,3*errs[0]),Tube(B.derivative(),3*errs[0])
    assert g.lower()>arb('.12') and b.lower()>arb('.15')
    assert norm(W-tau*X,1)+radius/(1-1/r)<abs(tau)  # no zero beyond x=0
    data,k0=profile(tau)
    Gs,G1s,G2s,Bs,B1s,Ps,P1s=[Tube(poly(z)) for z in data]
    # R = G*(P-Ps), evaluated without division.
    U=q1*g1+q*g2+2*g*(1-g)-Ps
    U1=q2*g1+2*q1*g2+q*g3+2*g1*(1-2*g)-P1s
    R=g*U-q*g1*g1
    R1=g1*U+g*U1-q1*g1*g1-2*q*g1*g2
    ep=R.size()/g.lower()
    ep1=(R1.size()+ep*g1.size())/g.lower()
    p,p1=Tube(Ps.p,ep),Tube(P1s.p,ep1)
    assert p.lower()>arb('.20')
    # K is constant on exact solutions. Evaluate at the right axis.
    a,d,f,h=g.right(),q1.right(),p.right(),p1.right()
    K=a*f*d*h-2*a*a*f*f+f**3
    assert K>arb('.01')
    errors=[(g-Gs).size(),(g1-G1s).size(),(g2-G2s).size(),
            (b-Bs).size(),(b1-B1s).size(),ep,ep1,abs(K-k0)]
    print('profile errors G,G1,G2,B,B1,P,P1,K', [float(t.upper()) for t in errors])
    print('K',K)
    assert all(t<arb('1e-9') for t in errors)
    return a,d,f,h,K


if __name__=='__main__':
    certify()
    certify(4)
