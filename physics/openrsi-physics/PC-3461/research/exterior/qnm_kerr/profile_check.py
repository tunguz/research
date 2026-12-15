"""Check the full tensor control against the gauge-invariant squashing profile."""
import numpy as np
import scipy.linalg as la
from scipy.interpolate import BarycentricInterpolator
from scipy.integrate import solve_ivp
from squashing import pencil, coeffs


def scalar_profile(x,omega,s=1.4,N=44):
    """Interpolate the EF master variable on the real radial interval."""
    z,L,R=pencil(N,s)
    w,V=la.eig(L,R)
    j=np.argmin(abs(w-omega))
    weights=(-1.)**np.arange(N+1)
    weights[[0,-1]]*=.5
    u=np.sqrt(s/x)
    return u**4*BarycentricInterpolator(z.real,V[:,j],wi=weights)(1-u)


def horizon_and_outer(x,omega,s=1.4,N=64):
    """Use the two ends of the bent scalar eigenvector, then integrate from infinity."""
    _,L,R=pencil(N,s,1.8)
    w,V=la.eig(L,R)
    j=np.argmin(abs(w-omega))
    om=w[j]
    u=np.sqrt(s/x)
    assert abs(u[0]-1)<1.e-12 and np.all((u[1:]>0)&(u[1:]<1))
    def rhs(t,y):
        a,b,c,d,e=coeffs(t,s)
        return [y[1],((b-1j*om*d)*y[1]-(c-1j*om*e)*y[0])/a]
    h=1.e-7
    sol=solve_ivp(rhs,(h,max(u[1:])),[1-1j*om*h/np.sqrt(s),-1j*om/np.sqrt(s)],
                  rtol=1e-13,atol=1e-14,method='DOP853',dense_output=True)
    assert sol.success
    return u**4*np.r_[V[0,j]/V[-1,j],sol.sol(u[1:])[0]]


def compare(mode,piecewise=False):
    """mode is a biaxial Mode in the qnm folder, at the 1.4 Kerr seed."""
    assert mode.bg.tau==0
    z=np.r_[0.,np.linspace(.24,.996,125)] if piecewise else np.linspace(.0,.996,125)
    x,w=np.polynomial.legendre.leggauss(16)
    g=mode.bg.jet(z,x)[0]
    h=mode.jet(z,x)[0]
    d=1.4**2*3.8
    r2=4*g[:,0,2,2]*(1-x[0]**2)
    # Average the fractional perturbation of each squared orbit radius.
    yy=h[:,:,3,3]/g[:,:,3,3]
    phi=x[None,:]/2
    xx=(h[:,:,4,4]-2*phi*h[:,:,3,4]+phi**2*h[:,:,3,3])*4/((1-x*x)*r2[:,None])
    xx=(xx+h[:,:,2,2]/g[:,:,2,2])/2
    ds=(yy-xx)/2+2*d/(3*r2[:,None]**2+d)*(xx+yy/2)
    S=np.sum(w*ds,axis=1)/2
    ref=(horizon_and_outer if piecewise else scalar_profile)(r2,mode.om)
    scaled=S/(1.4/r2)**2
    refscaled=ref/(1.4/r2)**2
    a=np.vdot(refscaled,scaled)/np.vdot(refscaled,refscaled)
    return max(abs(scaled-a*refscaled))/max(abs(scaled))


if __name__=='__main__':
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'qnm'))
    from pencil import Pencil,Background
    from panels import Multi,grid
    for n in (24,32,40,48,56):
        prob=Pencil(Background(0,scale=4.),n,(0,))
        om,Y=prob.near(5.2894-3.7054j,k=1)
        mode=prob.mode(om[0],Y[:,0])
        print('real',n,mode.om,compare(mode))
    w=5.289428628539509-3.705394793323247j
    for n in (12,16,20,24):
        prob=Multi(Background(0,scale=4.),grid(n),[0])
        om,Y=prob.near(w+.0001,k=1)
        mode=prob.mode(om[0],Y[:,0])
        err=compare(mode,piecewise=True)
        print('complex',n,mode.om,abs(om[0]-w),err)
        if n>=16:
            assert abs(om[0]-w)<1.e-6 and err<1.e-6
