"""Canonical check on the saved symmetry-preserving growing modes.
All integrals per unit angular coordinate volume. Use the stationary
time generator dual to v, whose growth rate is C sigma.
"""
from pathlib import Path
import sys
import csv
import numpy as np
from numpy.polynomial import legendre as leg

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'qnm'))
from sweep import read
from even import potential

e=np.einsum
inv=np.linalg.inv


def plus_trans(A):
    return A+A.swapaxes(-1,-2)


def tri(g,dg):
    """Change from advanced to static-slice coordinate tangent vectors."""
    a=[0,3,4]
    G=g[:,a,:][:,:,a]
    V=g[:,a,1:3]
    F=-inv(G)@V
    DF=-inv(G)[:,None]@(dg[:,:,a,1:3]+dg[:,:,a,:][:,:,:,a]@F[:,None])
    E=np.tile(np.eye(5),(len(g),1,1))
    D=np.zeros((len(g),5,5,5))
    E[:,a,1:3]=F
    D[:,:,a,1:3]=DF
    return E,D


def gauss(n):
    x,w=leg.leggauss(n)
    # Map values on the Gauss nodes to the integral from each point to 1.
    v=leg.legvander(x,n)
    c=leg.legint(np.eye(n),axis=0,lbnd=1.)
    return x,w,-e('ij,jk,kl->il',v,c,inv(v[:,:n]))


def coordinates(m,n,nx):
    t,u,M=gauss(n)
    x,v,L=gauss(nx)
    ends=np.log(m.grid.points.real[1:])
    ends=np.r_[-14.,-12.,ends]
    d=np.diff(ends)/2
    z=np.exp(ends[:-1,None]+d[:,None]*(1+t))
    w=d[:,None]*z*u
    g,dg,ddg=m.bg.jet(z.ravel(),x)
    E,D=tri(g.reshape(-1,5,5),dg.reshape(-1,5,5,5))
    G=m.bg.jet([1.],x,compact=True)[0].reshape(-1,5,5)
    a=[0,3,4]
    dFend=-(inv(G[:,a,:][:,:,a])@G[:,a,1:3])[:,0,1]
    end=-e('ij,j->i',L,dFend)
    # On each panel integrate dv/dz at fixed T inward from the outer endpoint.
    radial=E[:,0,1].reshape(len(d),n,nx)*z[:,:,None]*d[:,None,None]
    T=np.empty_like(radial)
    for k in reversed(range(len(d))):
        T[k]=end-e('ij,jl->il',M,radial[k])
        end=end-e('j,jl->l',u,radial[k])
    return z.ravel(),x,(w[:,:,None]*v).ravel(),T.ravel(),E,D,g,dg,ddg


def measure(m,n,nx):
    z,x,W,T,E,D,g,dg,ddg=coordinates(m,n,nx)
    lam=m.omega.imag
    assert m.omega.real==0
    def transform(g,dg):
        g=g.reshape(-1,5,5)
        dg=dg.reshape(-1,5,5,5)
        U=g@E
        Q=E.transpose(0,2,1)@U
        dQ=plus_trans(D.swapaxes(-1,-2)@U[:,None])
        dQ+=E.transpose(0,2,1)[:,None]@e('nki,nkab->niab',E,dg)@E[:,None]
        return Q,dQ
    G,dG=transform(g,dg)
    p,dp,_=m.jet(z,x)
    assert np.max(abs(p.imag))<1.e-15
    H,dH=transform(p.real,dp.real)
    h=G[:,1:,1:]
    dh=dG[:,1:,1:,1:]
    q=H[:,1:,1:]
    dq=dH[:,1:,1:,1:]
    I=inv(h)
    vol=np.sqrt(np.linalg.det(h))
    beta=e('nij,nj->ni',I,G[:,0,1:])
    beta[:,:2]=0.
    dbeta=e('nij,nkj->nki',I,dG[:,1:,0,1:]-e('nkij,nj->nki',dh,beta))
    dbeta[:,:,:2]=0.
    N=np.sqrt(e('ni,ni->n',beta,G[:,0,1:])-G[:,0,0])
    NN=N[:,None,None]
    # Variation of the lapse and shift. E and D are fixed by the background.
    u=e('nij,nj->ni',I,H[:,0,1:]-e('nij,nj->ni',q,beta))
    du=e('nij,nkj->nki',I,dH[:,1:,0,1:]-e('nkij,nj->nki',dq,beta)
         -e('nij,nkj->nki',q,dbeta)-e('nkij,nj->nki',dh,u))
    dNn=-(H[:,0,0]-2*e('ni,ni->n',beta,H[:,0,1:])+e('ni,nij,nj->n',beta,q,beta))/(2*N**2)
    K=-plus_trans(dbeta@h)/(2*NN)
    dK=(lam*q-plus_trans(dbeta@q+du@h)-e('nk,nkij->nij',u,dh))/(2*NN)-K*dNn[:,None,None]
    Ku=I@K@I
    dtr=e('nij,nij->n',I,dK)-e('nij,nij->n',q,Ku)
    trq=e('nij,nij->n',I,q)
    # Momentum perturbation divided by the background volume density.
    pi=I@dK@I-plus_trans(I@q@Ku)-I*dtr[:,None,None]+Ku*trq[:,None,None]/2
    sign=np.array([1.,1.,-1.,-1.])
    c=e('nij,nij,i,j->n',pi,q,sign,sign)
    # Connection A^a_i and the two transformed diagonal momentum blocks.
    V=h[:,2:,2:]
    iv=I[:,2:,2:]
    A=q[:,:2,2:]@iv
    DA=(dq[:,:2,:2,2:]-A[:,None]@dh[:,:2,2:,2:])@iv[:,None]
    F=DA[:,0,1,:]-DA[:,1,0,:]
    b=pi[:,:2,:2]@h[:,:2,:2]
    d=(pi[:,2:,2:]+plus_trans(A.transpose(0,2,1)@Ku[:,:2,2:]))@V
    pre=W*vol*np.exp(2*lam*T)
    B=e('nij,nji->n',b,b)
    J=e('nij,nji->n',d,d)
    trace=(np.trace(b,axis1=1,axis2=2)+np.trace(d,axis1=1,axis2=2))**2/3
    flux=.5*e('ni,nij,nj->n',F,V,F)/np.linalg.det(h[:,:2,:2])
    total=2*pre*N
    kinetic=np.sum(total*(B+J+flux-trace))
    mixed=lam*np.sum(pre*c)
    even=potential(h,dh,I,K,N,beta,dbeta,dg.reshape(-1,5,5,5),ddg.reshape(-1,5,5,5,5),q,dq,pi)
    energy=np.sum(total*even)
    return dict(tau=m.bg.tau,n=n,nx=nx,sigma=m.om.imag,kinetic=kinetic,mixed=mixed,
                difference=abs(kinetic/mixed-1),base=np.sum(total*B),fibre=np.sum(total*J),
                connection=np.sum(total*flux),trace=np.sum(total*trace),potential=energy,cancellation=abs(1+energy/kinetic))


if __name__=='__main__':
    writer=None
    for tau in (0.,.1,-.1,.25):
        mode=read(HERE.parent/'qnm_axis'/f'axis_{tau}.npz')
        for n,nx in [(10,16),(16,24),(21,32)]:
            row=measure(mode,n,nx)
            assert row['kinetic']>0 and row['mixed']>0 and row['difference']<1.e-5
            assert row['potential']<0 and row['cancellation']<1.e-4
            if writer is None:
                writer=csv.DictWriter(sys.stdout,fieldnames=row,lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            sys.stdout.flush()
