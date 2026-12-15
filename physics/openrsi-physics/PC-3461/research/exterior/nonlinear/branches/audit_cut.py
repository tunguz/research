"""Replace the interface by a graph with the same timelike symmetries."""
import numpy as np
from numpy.polynomial.legendre import Legendre
from scipy.integrate import quad
from audit import Projection, details, save
from axes import _background
from shoot_wall import wall,quotient
from solve import sample


class Tilt(Projection):
    def __init__(self,tau,tilt,n=22,m=6,**kwargs):
        self.tilt=tilt
        super().__init__(tau,n=n,m=m,**kwargs)

    def inside(self,mu):
        s=self.s
        d=s*s*(1+2*s)
        x=s/(1-self.z[0])
        C=2*np.sqrt(2*s*(1+s))*(2/s-1/(1+s))
        rho0=C*quad(lambda t:.5/np.sqrt(t+d/t),s,x,epsabs=1.e-15)[0]
        warp=_background(self.tau)[0]
        a,b,c=[rho0*(1+3*s)/s*warp.deriv(i)(mu) for i in range(3)]
        shape=Legendre.basis(4)*self.tilt
        f=np.exp(shape(mu))
        g=shape.deriv(1)(mu)
        G,h=quotient(*wall(self.tau,mu,f*a,N=self.N))
        scale=np.diag([self.factor/C,1,1])
        G=tuple(scale@k@scale for k in G)
        return G,h,f*(b+a*g),f*(c+2*b*g+a*(g*g+shape.deriv(2)(mu)))


def warm(old,p,data):
    y,a,w=data
    z=sample(old.z,old.u,p.z,p.u,y)[:,0].reshape(p.initial.shape)
    return p.balance((z,a,w))


def run():
    rows=[]
    for tau in (-6,4,0):
        p=Tilt(tau,0.)
        data=p.guess() if tau else (p.initial.copy(),0.,0.)
        for sign in (1,-1):
            old=data
            for k in range(1,6):
                q=Tilt(tau,sign*k*.002)
                old=q.balance(old,maxit=12)
            for n,m in ((22,6),(32,8),(44,10)):
                if n!=22:
                    refined=Tilt(tau,sign*.01,n,m)
                    old=warm(q,refined,old)
                    q=refined
                r=details(q,old)
                print(tau,q.tilt,n,m,'jump %.8g P4 %.7g rms %.7g ein %.3g Gauss %.2g'%(
                    r['jump'],r['trace_P4'],r['rms'],r['ein'],r['gauss_outer']),flush=True)
                assert abs(r['dJ'])<1.e-8
                assert r['gauss_inner']<1.e-7
                if n==44:
                    assert r['ein']<.001
                    if tau==0:
                        assert r['jump']<1.e-6
                rows.append(dict(tau=tau,tilt=q.tilt,n=n,m=m,**r))
    save('audit_cut.csv',rows)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
