"""U(2)-maximal helicity-2 sector of the extremal equal-spin Kerr-AdS5 black hole."""
import numpy as np
import scipy.linalg as la
from squashing import pencil as neutral


def pencil(N,s,K,k=0.):
    z,L,R=neutral(N,s,k)
    u=1-z
    b=1+2*s
    c=16*s**3+88*s*s+88*s+24
    W0=4*(9+18*b*u**4+c*u**6-3*b*b*u**8)/(3+b*u**4)**2
    W=2*K**2/(1+b*u**4)-2*K
    omega=np.sqrt(1+.5/s)
    h=(1+b)*omega
    C=-h*u**4/(1+b*u**4)
    Cz=4*h*u**3/(1+b*u**4)**2
    L=L+np.diag(u*(W0-W))-2*K*C[:,None]*R-1j*K*np.diag(np.sqrt(s)*u*np.sqrt(1+b*u**4)*Cz)
    return z,L,R


def growing(N,s,K,k=0.):
    """Candidate list only. Discard roots that drift with grid or contour."""
    z,L,R=pencil(N,s,K,k)
    vals=la.eigvals(L,R)
    omega=np.sqrt(1+.5/s)
    return sorted((w for w in vals if 0<w.real<2*K*omega and w.imag>0),key=lambda w:-w.imag)


if __name__=='__main__':
    for n in [64,96,128,160]:
        vals=growing(n,1.4,4)
        print(n,*vals)
