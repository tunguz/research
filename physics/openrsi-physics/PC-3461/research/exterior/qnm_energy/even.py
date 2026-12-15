"""Direct even ADM Hamiltonian Hessian using only first perturbation derivatives.
This evaluates U/2 divided pointwise by the background lapse times volume.
"""
import numpy as np
e=np.einsum


def plus(a):
    return a+a.swapaxes(-1,-2)


def potential(h,dh,I,K,N,beta,dbeta,dg,ddg,q,dq,pi):
    # Projection to the even sector in the original canonical coordinates.
    mask=np.array([0,0,1,1])
    diag=mask[:,None]==mask
    q=q*diag
    dq=dq*diag
    pi=pi*(~diag)
    V=I@q
    t=e('nii->n',V)/2
    s=t*t/2-e('nij,nji->n',V,V)/4
    A=I@K
    B=A@V+pi@h
    C=pi@q
    kinetic=e('nii->n',B@B+2*A@C-2*t[:,None,None]*(A@B)+(t*t-s)[:,None,None]*(A@A))
    shift=e('nij,nij->n',pi,plus(dbeta@q))/N
    # Levi-Civita connection of the slice.
    def gamma(d):
        return e('nkl,nijl->nkij',I,plus_first(d))/2
    def plus_first(d):
        return d+d.swapaxes(-3,-2)-d.transpose(0,2,3,1)
    G=gamma(dh)
    # D log(N) from raw Killing block. Uses only axial and time components.
    vec=np.column_stack((np.ones(len(h)),-beta))
    dN2=-e('na,niab,nb->ni',vec,dg[:,1:],vec)
    ddN2=-e('na,nijab,nb->nij',vec,ddg[:,1:,1:],vec)+2*dbeta@h@dbeta.swapaxes(-2,-1)
    L=dN2/(2*N[:,None]**2)
    H=(ddN2-e('nkij,nk->nij',G,dN2))/(2*N[:,None,None]**2)-L[:,:,None]*L[:,None,:]
    # Background spatial Ricci from the stationary K evolution equation.
    Ric=H-4*h+2*K@I@K+plus(dbeta@K)/N[:,None,None]
    # Inverse metric density and Christoffel expansion to second order.
    Dq=dq-plus(e('nkij,nkl->nijl',G,q))
    U=gamma(Dq)
    Z=-e('nkl,nlij->nkij',V,U)
    dt=e('nijk,njk->ni',Dq,I)/2
    P1=t[:,None,None]*I-V@I
    P2=s[:,None,None]*I-V@P1
    S=L[:,:,None,None]*P1[:,None]+dt[:,:,None,None]*I[:,None]-I[:,None]@Dq@I[:,None]
    D=L[:,:,None,None]*I[:,None]
    def divergence(V,S):
        return e('njij,nkki->n',S,V)-e('nkij,nkij->n',S,V)
    quadratic=e('nkkl,nlij->nij',U,U)-e('nkjl,nlik->nij',U,U)
    curv=(e('nij,nij->n',P2,Ric)+12*s+e('nij,nij->n',I,quadratic)
          +divergence(U,S)+divergence(Z,D))
    return kinetic+shift-curv
