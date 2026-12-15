"""Match a finite Gaussian null collar to the round exterior at a timelike cut."""
import numpy as np
from scipy.integrate import quad
from numpy.polynomial.legendre import leggauss
from deturck import metric, reference, christoffel
from solve import Problem, sample, mesh
from shoot_wall import wall, quotient
from axes import _background, _source
from gram import normalized, spin_density


def collar(tau,s,z,mu,factor=1.,N=12):
    """Pull back the Gaussian null orbit block and projected section metric.

    The cut rho(mu) gives constant leading-order static throat radius.
    Its time normalization is calibrated by exact corotating Kerr.
    """
    d=s*s*(1+2*s)
    x=s/(1-z)
    C=2*np.sqrt(2*s*(1+s))*(2/s-1/(s+1))
    rho0=C*quad(lambda t:.5/np.sqrt(t+d/t),s,x,epsabs=1.e-15)[0]
    warp=_background(tau)[0]
    rho=[rho0*(1+3*s)/s*warp.deriv(i)(mu) for i in range(3)]
    G,h=quotient(*wall(tau,mu,rho[0],N=N))
    scale=np.diag([factor/C,1,1])
    G=tuple(scale@g@scale for g in G)
    return G,h,rho[1],rho[2]


def cut(G,h,m,l):
    """Induced fields and second fundamental form in the normal toward infinity."""
    g,dg,_=G
    H,dh,_=h
    tangent=np.stack([m,np.ones_like(m)],axis=1)
    covector=np.stack([np.ones_like(m),-m],axis=1)
    norm=np.einsum('pij,pj->pi',np.linalg.inv(H),covector)
    length=np.sqrt((norm*covector).sum(1))
    K=.5*np.einsum('pi,piab->pab',norm/length[:,None],dg)
    B=np.einsum('pij,pi,pj->p',H,tangent,tangent)
    ga=christoffel(h)[2]
    q=(l+np.einsum('pijk,pi,pj,pk->p',ga,tangent,tangent,covector))
    return g,B,K,-q/(length*B)


def ratios(s,z,mu,G,B):
    """Unknowns with fixed boundary values. A and c are left free."""
    q=1-mu**2
    x=s/(1-z)
    d=s*s*(1+2*s)
    Om=np.sqrt((1+2*s)/(2*s))
    w0=Om*(x-s)*(x+s)/(x*x+d)
    N0=(x-s)**2*(x+1+2*s)/(x*x+d)
    H=G[:,1,2]/G[:,1,1]
    b=G[:,1,1]
    F=(G[:,2,2]-b*H*H)/q
    T=G[:,0,1]/b
    V=(G[:,0,2]-T*H*b)/(F*q)
    W=T-H*V
    N=b*T*T+F*q*V*V-G[:,0,0]
    return np.stack([mu*0,np.log(4*q*B/x),mu*0,np.log(N/N0),
                     np.log(b/(x+d/x)),np.log(F/(q*B))/q,(H-mu/2)/q,
                     W/w0-1,V/w0],axis=1)


class Match(Problem):
    def __init__(self,tau,n,m,depth,factor=1.,omega=0.,s=None,ref_power=3,N=12):
        super().__init__(tau,n,m,depth=depth,s=s,ref_power=ref_power)
        self.depth,self.factor,self.omega,self.N=depth,factor,omega,N
        G,B,_,_=cut(*self.inside(self.u))
        initial=ratios(self.s,self.z[0],self.u,G,B)
        initial[:,[0,2]]=self.bc[:,[0,2]]
        self.initial=initial[None,:,:]*((1-self.z[:,None,None])/(1-self.z[0]))**ref_power
        # omega is the fractional shift of the asymptotic angular velocity.
        self.initial[:,:,7]+=omega*((self.z[:,None]-self.z[0])/(1-self.z[0]))**2
        self.ref=reference(self.s,self.zz,self.uu,self.jet(self.initial))

    def inside(self,mu):
        return collar(self.tau,self.s,self.z[0],mu,self.factor,self.N)

    def restart(self,y):
        t=self.initial.copy()
        t[self.part][self.active]=y[self.part][self.active]
        return t

    def outside(self,y,z,mu):
        r,u=mesh(z,mu)
        return metric(self.s,r,u,sample(self.z,self.u,z,mu,y))[:2]

    def gap(self,y,mu):
        G,h=self.outside(y,self.z[:1],mu)
        gi,bi,ki,li=cut(*self.inside(mu))
        go,bo,ko,lo=cut(G,h,mu*0,mu*0)
        def frame(m):
            return normalized(gi,h[0],m,h[0]*0)[0]
        return frame(go-gi),bo/bi-1,frame(ko-ki),lo-li

    def spin(self,y,z,nq=36):
        u,w=leggauss(nq)
        G,h=self.outside(y,z,u)
        v=spin_density(G[0],G[1],h[0]).reshape(len(z),nq,2)
        return v[:,:,0]@w

    def stats(self,y):
        z=np.exp(-self.depth*(.5+.5*np.cos(np.pi*(np.arange(self.n)+.5)/self.n)))
        err=self.check(y,z,np.linspace(.0,.995,21))
        u=np.linspace(0,.99,32)
        m,b,k,l=self.gap(y,u)
        j=self.spin(y,np.exp(-self.depth*np.linspace(1,.1,6)))
        return dict(ein=err[0].max(),xi=err[1].max(),det=err[2].max(),
                    metric=max(abs(m).max(),abs(b).max()),jump=max(abs(k).max(),abs(l).max()),
                    equator=k[0,1,1],meridian=l[0],J=j[0],drift=np.ptp(j),
                    dJ=j[0]-2*_source()[self.tau][1]['j_left'])
