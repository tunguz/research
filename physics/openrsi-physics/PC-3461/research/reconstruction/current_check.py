"""Compare the 5D symplectic current with the independently reduced current.

On T=0 and |log r|<79, the packet is a positive constant multiple of
r^(-1/2) cos(pi log(r)/160). Both sides here omit that common constant.
We take the Hermitian pairing of one Fourier component and omit the
common angular period factor. See energy.md for the normalization.
"""
import numpy as np
from scipy.special import roots_legendre
from scipy.integrate import quad
import data
import einstein


def current(metric,pert):
    """Return 32 pi G5 sqrt(-g) times (w^v, w^r) in coordinate components."""
    g,dg,_ = metric
    h,dh,ddh = pert
    k,dk = dh[0],ddh[0]
    inv = np.linalg.inv(g)
    first = dg+dg.swapaxes(0,1)-dg.transpose(1,2,0)
    gamma = .5*np.einsum('kl,ijl->kij',inv,first)
    def D(A,dA):
        t = np.einsum('mij,mk->ijk',gamma,A)
        return dA-t-t.swapaxes(1,2)
    def project(B,DA):
        up = np.einsum('if,jd,ij->fd',inv,inv,B.conj())
        assert abs(np.einsum('ij,ij',B,inv))<1.e-9
        return (2*np.einsum('ae,fd,def->a',inv,up,DA)
                -np.einsum('ad,ef,def->a',inv,up,DA))
    w = project(k,D(h,dh))-project(h,D(k,dk))
    return np.sqrt(-np.linalg.det(g).real)*w[:2].real


def compare_fields(tau,x,r,mode):
    """Compare the output data with a second implementation in a local shear."""
    g,h = einstein.metric(mode,x,r0=r)
    _,_,_,lam,c = data.eigenmode(tau)
    j = abs(c).argmax()
    phase = c.flat[j]/mode[4].flat[j]
    assert abs(abs(phase)-1)<1.e-9
    prefactor = phase*data.envelope(0.)[0]
    err = np.max(abs(einstein.curvature(g,h)[-1]))
    A,P = 1/g[0][2,2].real,g[0][3,3].real
    # Dual frame in the angular gauge omega(x)=0.
    frame = np.array([[1/r,0.,0.,-1.,0.],[0.,r,0.,0.,0.],[0.,0.,np.sqrt(A),0.,0.],
                      [0.,0.,0.,0.,np.sqrt(P/A)],[0.,0.,0.,1/np.sqrt(P),0.]])
    lift = lambda T: np.einsum('ia,ab,jb->ij',frame,T,frame)
    S = lift(h[0])
    St = lift(h[1][0])
    R = lift(einstein.curvature(g,h)[1][1,:,1,:])[2:,2:]*r**2
    p = data.eigenmode(tau)[2]
    for theta in ([0.] if not p else [0.,np.pi/2]):
        expected = data.initial(tau,x,np.log(r),theta/p if p else 0.)
        for tensor,actual in zip((S,St,R),expected):
            delta = actual-(np.exp(1j*theta)*prefactor*tensor).real
            err = max(err,np.max(abs(delta)))
    return err


def check(tau):
    mode = einstein.mode(tau,36)
    lam = mode[3]
    x,w = roots_legendre(64)
    defects = []
    for r in (.75,1.,1.5):
        f = np.cos(data.freq*np.log(r))/np.sqrt(r)
        reduced = np.array([(lam+.25+data.freq**2)*f*f,0.])
        direct = sum(weight*current(*einstein.metric(mode,q,r0=r)) for q,weight in zip(x,w))
        print('r',r,'integrated (v,r) current',direct,'prediction',reduced)
        defects.append(np.max(abs(direct-reduced)))
    error = max(compare_fields(tau,x,r,mode) for x in (-.85,-.25,0.,.4,.85)
                for r in (.75,1.,1.5))
    print('max frame, curvature and Einstein residual',error)
    assert error<1.e-9 and max(defects)<1.e-9

    def integral(i):
        return 2*quad(lambda y: data.envelope(y)[i]**2,0.,81.,points=[79.,80.],
                      epsabs=1.e-12,epsrel=1.e-12)[0]
    ratio = integral(1)/integral(0)
    print('packet radial quotient',ratio,'normalized energy',lam+.25+ratio)
    assert ratio<(np.pi/(data.width-np.pi))**2 and lam+.25+ratio<0


if __name__=='__main__':
    for tau in (-6,4):
        print('tau',tau)
        check(tau)
