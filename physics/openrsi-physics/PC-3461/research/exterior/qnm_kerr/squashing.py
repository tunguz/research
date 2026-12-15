"""U(2)-invariant squashing quasinormal modes of extremal equal-spin Kerr-AdS5."""
import numpy as np
import scipy.linalg as la


def coeffs(u,s):
    a=2+1/s
    d=s*s*(1+2*s)
    c=16*s**6+88*s**5+88*s**4+24*s**3
    b=1+2*s
    A=(1-u*u)**2*(1+a*u*u)
    Az=4*u*(1-u*u)*(1+a*u*u)-2*a*u*(1-u*u)**2
    g=np.sqrt(1+b*u**4)
    gz=-2*b*u**3/g
    W=4*(9+18*b*u**4+c/s**3*u**6-3*b*b*u**8)/(3+b*u**4)**2
    return (s*u*A/2,s*(u*Az-5*A)/2,-2*s*Az-W*u,np.sqrt(s)*u*g,np.sqrt(s)*(u*gz-5*g)/2)


def pencil(N,s=1.4,k=0.):
    z=np.sin(np.pi*np.arange(N+1)/(2*N))**2
    v=(-1.)**np.arange(N+1)
    v[[0,-1]]/=2
    D=v[None,:]/v[:,None]/(z[:,None]-z[None,:]+np.eye(N+1))
    D-=np.diag(D.sum(1))
    zj=1-1j*k*(1-z)*(1-3*z)
    zjj=1j*k*(4-6*z)
    z=z-1j*k*z*(1-z)**2
    DD=np.einsum('ij,jk->ik',D,D)/zj[:,None]**2-D*zjj[:,None]/zj[:,None]**3
    D=D/zj[:,None]
    a,b,c,d,e=coeffs(1-z,s)
    lhs=a[:,None]*DD+b[:,None]*D+np.diag(c)
    rhs=d[:,None]*D+np.diag(e)
    return z,lhs,1j*rhs


def modes(N,s=1.4,k=0.):
    z,L,R=pencil(N,s,k)
    w=la.eigvals(L,R)
    return sorted((a for a in w if a.real>1.e-5 and a.imag<.01 and abs(a)<40),key=abs)


if __name__=='__main__':
    for n in [24,32,40,48,64,96,128,160,192]:
        w=modes(n)
        print(n," ".join("%.7g%+.7gi"%(x.real,x.imag) for x in w[:8]))
