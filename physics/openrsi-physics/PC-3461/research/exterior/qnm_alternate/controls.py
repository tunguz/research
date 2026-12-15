"""Analytic gauge test and Schwarzschild-AdS5 physical control.

Here f=1+r²−2/r², z=1−1/r, r+=1 and lambda=-i*omega.
"""
import numpy as np
from numpy.polynomial import Chebyshev as Cheb,Polynomial as P
from scipy import linalg
import filter_mode as fm

x=P([1,-1])
one=P([1])
u=P([0,1])
q=one-u*u
F=one+x**2-2*x**4


def gterms():
    return [(0,0,-F,one),(0,1,one,one),(2,2,one/4,None),
            (3,3,one,one),(3,4,one,u/2),(4,4,one/4,one)]


def jet(terms,z,mu,weight,lam=0):
    """Terms are symmetric even when an off-diagonal appears just once."""
    z,mu=np.atleast_1d(z),np.atleast_1d(mu)
    c=np.zeros((3,3,len(z),len(mu),5,5),dtype=complex if lam else float)
    for i,j,r,y in terms:
        R=np.vstack([r.deriv(k)(z) for k in range(3)])
        if y is None:
            U=np.vstack([1/q(mu),2*mu/q(mu)**2,2/q(mu)**2+8*mu**2/q(mu)**3])
        else:
            U=np.vstack([y.deriv(k)(mu) for k in range(3)])
        c[...,i,j]+=np.einsum("ku,mv->kmuv",R,U)
        if i!=j:
            c[...,j,i]=c[...,i,j]
    w=(1-z)[None,:,None,None,None]
    if weight:
        c[2]=c[2]-2*weight*c[1]/w+weight*(weight-1)*c[0]/w**2
        c[1]=c[1]-weight*c[0]/w
        c*=w[None]**weight
    g=c[0,0]
    d=np.zeros(g.shape[:2]+(5,5,5),g.dtype)
    t=np.zeros(g.shape[:2]+(5,5,5,5),g.dtype)
    d[:,:,1],d[:,:,2]=c[1,0],c[0,1]
    t[:,:,1,1],t[:,:,2,2]=c[2,0],c[0,2]
    t[:,:,1,2]=t[:,:,2,1]=c[1,1]
    d[:,:,0]=lam*g
    t[:,:,0]=t[:,:,:,0]=lam*d
    return g,d,t


class Background:
    clock=1.
    def jet(self,z,mu,compact=False):
        return jet(gterms(),z,mu,0 if compact else -2)


class Mode:
    bg=Background()
    def __init__(self,omega,terms,K=0):
        self.omega=omega
        self.terms=terms
        self.K=K
    def jet(self,z,mu,scaled=False):
        h,d,t=jet(self.terms,z,mu,0 if scaled else 2,-1j*self.omega)
        d[:,:,3]=2j*self.K*h
        t[:,:,3]=t[:,:,:,3]=2j*self.K*d
        return h,d,t


def gauge(omega,K=0):
    """X=x^5 q^(K/2) (∂z+∂psi) exp(-i omega v + 2 i K psi)."""
    assert K>=0 and K%2==0
    p=q**(K//2)
    terms=[]
    for i,j,r,y in gterms():
        f=(p*y if y is not None else q**(K//2-1) if K else None)
        terms.append((i,j,x*r.deriv()+2*r,f))
        for a,b in ([(i,j),(j,i)] if i!=j else [(i,j)]):
            if b in (1,3):
                terms.append((a,0,-1j*omega*x*r*(1+(a==0)),f))
                terms.append((a,1,-5*r*(1+(a==1)),f))
                if K:
                    terms.append((a,2,x*r*(1+(a==2)),p.deriv()*y))
                    terms.append((a,3,2j*K*x*r*(1+(a==3)),f))
    return Mode(omega,terms,K)


def tensor(omega,U):
    # Homogeneous traceless angular tensor eta²−sigma/2.
    return Mode(omega,[(3,3,U,one),(3,4,U,u/2),(2,2,-U/8,None),
                       (4,4,U,u**2/4-q/8)])


def fundamental(n):
    """Chebyshev polynomials including both endpoints. Coefficients in z."""
    z=(1-np.cos(np.arange(n)*np.pi/(n-1)))/2
    r=x(z)[:,None]
    D,Dr,Drr=(np.column_stack([Cheb.basis(k,domain=[0,1]).deriv(j)(z)
                                for k in range(n)])*(-1)**j for j in range(3))
    A=r*F(z)[:,None]*Drr+(5*F(z)-x(z)*F.deriv()(z))[:,None]*Dr-32*r**3*D
    B=2*r*Dr+5*D
    v,Y=linalg.eig(A,B)
    k=min((k for k,w in enumerate(1j*v) if w.real>1 and w.imag<0),
          key=lambda k:abs(v[k]))
    U=Cheb(Y[:,k],domain=[0,1])
    return tensor(1j*v[k],U/U(1))


def check():
    for n in [12,20,32,44]:
        mode=fundamental(n)
        print(n,mode.omega,fm.report(mode))
    G=gauge(mode.omega)
    diag=fm.report(G)
    print("X",diag)
    assert diag['ein']<1e-9 and diag['physical']<1e-8 and diag['stress']<1e-10
    assert diag['lorenz']>1.e-3
    assert fm.orbit_signal(G)<1e-12 and np.isnan(diag['ward'])
    rotating=gauge(-1.3+.1j,K=4)
    R=fm.report(rotating)
    print("X rotating",R)
    assert R['ein']<1e-9 and R['stress']<1e-10 and fm.orbit_signal(rotating)<1e-12
    h=fm.report(mode,z=np.linspace(0,.95,19))
    assert max(h[key] for key in ('ein','lorenz','trace','ward','bdy_trace','bdy_lorenz'))<1e-8
    assert h['physical']>.1 and h['stress']>.1
    assert fm.orbit_signal(mode)>.8 and max(fm.charge_test(mode))<1e-10
    combo=Mode(mode.omega,mode.terms+G.terms)
    z=np.linspace(.11,.9,16)
    mu=np.polynomial.legendre.leggauss(13)[0]
    def invariants(m):
        v=fm.invariant(fm.unpack(m.bg.jet(z,mu)),fm.unpack(m.jet(z,mu),-1j*m.omega),
                       -1j*m.omega)[0]
        t=fm.stress(fm.unpack(m.bg.jet(np.ones(1),mu,compact=True)),
                    fm.unpack(m.jet(np.ones(1),mu,scaled=True),-1j*m.omega))[0]
        return v,t
    for a,b in zip(invariants(mode), invariants(combo)):
        assert abs(a-b).max()<1e-8
    print("PASS field, Lorenz, gauge-invariance and stress tests")


if __name__=='__main__':
    check()
