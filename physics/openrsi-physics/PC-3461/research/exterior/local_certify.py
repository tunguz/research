"""Validate the absence of stationary biaxial resonances p=1,...,12.

See local.md for the tail estimate, analytic quadrature bound, and geometric
consequences. Uses the two exact power-series background certificates.
"""
from pathlib import Path
import csv
from math import factorial
import sys

from flint import arb, acb, arb_mat as Mat, arb_poly as Poly, ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'spectrum'))
import audit_existence as bg

N = 40
NQ = 352
SPINS = (0,1,1,2,2)
INDICES = [(j,i,s) for j in range(N+1) for i,s in enumerate(SPINS) if j>=s]
M = len(INDICES)


class Geometry:
    def __init__(self,tau):
        _,_,_,_,K = bg.certify(tau)
        self.K = K
        # Same 224-bit center as in the contraction test.
        assert ctx.prec==224
        init,_ = bg.profile(tau)
        L = bg.multiplier(init[3])
        G,_ = bg.initialize([i for i in range(102) if i!=1],L,init,tau)
        Q = bg.delta_q(G)+1-bg.X*bg.X
        B = Poly([sum(-Q[k] for k in range(i+2,Q.length(),2)) for i in range(Q.length()-2)])
        self.g = [G]
        self.b = [B,B.derivative()]
        for _ in range(3):
            self.g.append(self.g[-1].derivative())

    def values(self,x,outer=False):
        r = arb('1.09') if outer else arb(1)
        def err(k):
            e = arb('1e-17')*factorial(k)/(1-r/arb('1.16'))**(k+1)
            return acb(arb(0,e),arb(0,e)) if outer else arb(0,e)
        g,g1,g2,g3 = [p(x)+err(k) for k,p in enumerate(self.g)]
        b,b1 = [p(x)+3*err(k) for k,p in enumerate(self.b)]
        q = (1-x*x)*b
        q1 = -2*x*b+(1-x*x)*b1
        p = q1*g1+q*g2-q*g1*g1/g+2*g*(1-g)
        p1 = (2*g*g1+2*q1*g2+q*g3
              -q1*g1*g1/g-2*q*g1*g2/g+q*g1**3/g**2)
        return g,g1,g2,b,b1,p,p1

    def real(self,x):
        g,g1,g2,b,b1,p,p1 = self.values(x)
        A = (1-x*x)*b/g
        dA = ((1-x*x)*b1-2*x*b-A*g1)/g
        # On closed cells use A>=0, with no square root near the axes.
        t = self.K.sqrt()/(2*g*p)
        m = A*p1/(2*p)
        R0 = A*g2+dA*g1/2-A*g1**2/(2*g)-g
        R1 = (dA/2-m)*g1-g
        R2 = p/(2*g)+m*g1-g
        return g,g1,b,b1,p,p1,A,dA,t,R0,R1,R2

    def bound(self):
        # Maximum principle on the Bernstein ellipse of radius 3/2.
        for i in range(512):
            a = (arb(2*i+1,1))*arb.pi()/1024
            s,c = a.sin_cos()
            x = acb(13*c/12,5*s/12)
            g,g1,g2,b,b1,p,p1 = self.values(x,True)
            for value in (g,b,p):
                assert value.real>arb('.1') and abs(value)<1
            for value in (g1,g2,b1,p1):
                assert abs(value)<2
        assert 0<self.K<1
        # Real estimates for the energy and connection.
        for i in range(512):
            x = arb(2*i+1-512,1)/512
            g,g1,b,b1,p,p1,A,dA,t,R0,R1,R2 = self.real(x)
            assert b>arb('.18') and g>0 and p>0
            assert (p+A*g1*g1)/g<2
            assert R0**2+R1**2+R2**2+2*A*t*t*g1*g1<1
            assert g*(12*t*t+A*((p1/p)**2+(b1/b-g1/g-p1/p)**2))<4


def frame_basis():
    return [Mat(u)/arb(d).sqrt() for d,u in [
        (6,[[-1,0,0],[0,-1,0],[0,0,2]]),
        (2,[[0,0,1],[0,0,0],[1,0,0]]),
        (2,[[0,0,0],[0,0,1],[0,1,0]]),
        (2,[[1,0,0],[0,-1,0],[0,0,0]]),
        (2,[[0,1,0],[1,0,0],[0,0,0]])]]


def comm(m,x):
    a=m*x
    return a+a.transpose()


def channel_blocks(profile,x,T):
    """Action on each angular direction and its first and second x jets."""
    g,g1,b,b1,p,p1,A,dA,t,r0,r1,r2 = profile.real(x)
    u,j = A.sqrt(),p.sqrt()
    a = u*p1/(2*p)
    v = dA/(2*u)-a
    t1 = -t*(g1/g+p1/p)
    V = 2-3*p/(2*g)+3*g+A*g1*g1/(2*g)
    R = Mat([[r0,0,0],[0,r1,t*u*g1],[0,t*u*g1,r2]])
    W = Mat([[-u*g1],[0],[j]])
    dk = 2*j*Mat([[0,t,a],[-t,0,0],[-a,0,0]])
    def skew(x,y,z):
        return Mat([[0,-x,-y],[x,0,-z],[y,z,0]])
    om = [skew(0,0,-t),skew(v,t,0),skew(t,a,0)]
    om1 = skew(0,0,-t1)
    def first(d):
        div = Mat([[sum(d[i][k,i] for i in range(3))] for k in range(3)])
        dual = [a*W for a in d]
        return 2*(W*div.transpose()-Mat([[dual[i][k,0] for k in range(3)] for i in range(3)]))
    zero = Mat(3,3)
    C = []
    for e in T:
        de = [comm(m,e) for m in om]
        lap = u*comm(om1,e)+(a+v)*de[0]
        for o,oe in zip(om,de):
            lap += comm(o,oe)
        other = (V*e+(6*R-dk)*e+first(de)-g*lap-u*g1*de[0])
        slope = -(g*dA+A*g1)*e-2*g*u*de[0]+first([u*e,zero,zero])
        def project(D):
            return [sum(c*d for c,d in zip(f.entries(),D.entries())) for f in T]
        C.append((project(other),project(slope), -g*A))
    return C


def modes(x):
    """Legendre derivatives through order four, regular spin factors included."""
    h = 1-x*x
    rho = h.sqrt()
    old = [arb(0)]*5
    new = [arb(1)]+[arb(0)]*4
    for j in range(N+1):
        for s in range(min(j,2)+1):
            scale = rho**s*(arb((2*j+1)*factorial(j-s))/(2*factorial(j+s))).sqrt()
            ell = -s*x/h
            ell1 = -s*(1+x*x)/h**2
            p,q,w = new[s:s+3]
            yield j,s,(scale*p, scale*(q+ell*p), scale*(w+2*ell*q+(ell**2+ell1)*p))
        old,new = new,[((2*j+1)*(x*new[i]+i*new[i-1])-j*old[i])/(j+1) for i in range(5)]


def moments(profile):
    # Two Gram matrices for the unweighted section inner product.
    assert N==40 and NQ==352
    # Supremum of each Gram integrand on the 3/2 ellipse, see local.md.
    assert 24*arb('1e92')*(arb(2)/3)**(2*NQ)<arb('1e-24')
    T = frame_basis()
    n = M
    H = Mat(n,5*NQ)
    B = Mat(n,5*NQ)
    for ix in range(NQ):
        x,w = arb.legendre_p_root(NQ,ix,weight=True)
        w = w.sqrt()
        C = channel_blocks(profile,x,T)
        l = {(j,s):(w*p,w*q,w*r) for j,s,(p,q,r) in modes(x)}
        for i,(j,a,s) in enumerate(INDICES):
            p,q,r = l[j,s]
            B[i,5*ix+a] = p
            U,D,V = C[a]
            for k in range(5):
                H[i,5*ix+k] = p*U[k]+q*D[k]+(r*V if a==k else 0)
    def enclose(A):
        return Mat(n,n,[v+arb(0,'1e-24') for v in A.entries()])
    C = enclose(H*B.transpose())
    R = enclose(H*H.transpose())
    assert (C-C.transpose()).contains(Mat(n,n))
    return C,R


def run():
    rows = []
    for tau in (-6,4):
        print('Checking',tau,flush=True)
        geom=Geometry(tau)
        ctx.prec=130
        geom.bound()
        print('geometry bounded',flush=True)
        C,R=moments(geom)
        print('moments',C[0,0],R[0,0],flush=True)
        I = Mat([[int(i==j) for j in range(M)] for i in range(M)])
        S = R-C*C.transpose()
        for k in range(1,13):
            mu=k*(k+1)
            A=(C-mu*I).inv()
            error=(A*S*A.transpose()).trace()
            tail=((arb(mu+10).sqrt()+arb(3).sqrt()+2)**2/arb('.18')+4)/((N+1)*(N+2))
            # Necessary condition for a normalized resonant eigenvector:
            # 1 <= tail + error. All comparisons are on balls, not floats.
            assert 0 <= error.upper() and error < arb('.005')
            assert tail + error < arb('.898')
            def up(v):
                return int((v.upper()*10**8).ceil().unique_fmpz())/10**8
            rows.append([tau,k,mu,up(error),up(tail),up(tail+error)])
        print('PASS  no invariant resonance at p=1,...,12 for tau',tau,flush=True)
    with (HERE/'local_certificate.csv').open('w', newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['tau','p','target','low_squared_upper','tail_squared_upper','total_upper'])
        writer.writerows(rows)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for interval verification.')
    run()
