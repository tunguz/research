"""Linearized complement to the symmetric finite-cut equations in hunt.py."""
from pathlib import Path
import csv
import sys
import numpy as np
from scipy.linalg import lu_factor, lu_solve
from numpy.polynomial import chebyshev as cheb
from scipy.linalg.blas import dgemm

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from hunt import load, DEPTH
from balanced import Balanced
from experiment import refine
from solve import sample, PARITY, transform
from deturck import metric
from gram import spin_density


def odd_matrix(p,y):
    """Unknowns on the positive half grid, plus the second angular velocity."""
    f=p.jet(y)
    _,I=p.operator(f)
    n=len(p.index)
    # Every independent variation takes the opposite angular parity.
    saved=p.operators
    p.operators={k:saved[-k] for k in (1,-1)}
    try:
        J=p.jac(f,I)
    finally:
        p.operators=saved
    A=np.empty((n+1,n+1))
    A[:-1,:-1]=J
    # V/W0 = constant on the outer edge. Its angular derivative vanishes.
    jet=np.zeros_like(f)
    jet[:,[0,1,3],8]=np.repeat(transform(p.z,p.u,p.z[:-1],p.u,1)[0][:,:,-1].T,p.m,axis=0)
    A[:-1,-1]=p.operator(f+1.e-24j*jet)[0].ravel()[p.index].imag*1.e24
    u=p.quad
    g=sample(p.z,p.u,p.z[:1],u,y).astype(complex)
    grad=np.zeros_like(y)
    for i in range(3):
        for j,par in enumerate(PARITY):
            g[:,i,j]+=1.e-24j
            G,h,_=metric(p.s,p.z[0]+0*u,u,g)
            data=spin_density(G[0],G[1],h[0])[:,1]
            grad[:,:,j]+=np.einsum('p,pq->q',data.imag*1.e24*p.wt,p.matrix[-par][i]).reshape(-1,p.m)
            g[:,i,j]-=1.e-24j
    A[-1,:-1]=grad.ravel()[p.index]
    A[-1,-1]=sum(grad[-1,:,8])
    return A


def full(p,y,z,u):
    """Interpolate a sum of both parities on 2m signed nodes."""
    az,_=transform(p.z,p.u,z,u,1)
    n=2*p.m
    v=cheb.chebvander(np.r_[-p.u[::-1],p.u],n-1)
    coeff=np.linalg.inv(v)
    jets=[]
    for i,j in ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2)):
        b=np.einsum('ab,bc->ac',cheb.chebvander(u,n-1-j),cheb.chebder(coeff,j))
        jets.append(np.einsum('ia,jb,abl->ijl',az[i],b,y))
    return np.stack(jets,axis=2).reshape(-1,6,9)


def test(p,y,A):
    """Compare the assembled matrix to one complex direction on both hemispheres."""
    r=np.random.default_rng(3461).standard_normal(len(A))
    v=np.zeros_like(y)
    v[p.part][p.active]=r[:-1]
    v[-1,:,8]=r[-1]
    step=1.e-22j
    pair=np.concatenate([(y-step*v)[:,::-1]*PARITY,y+step*v],axis=1)
    a=full(p,pair,p.z[:-1],p.u)
    b=full(p,pair,p.z[:-1],-p.u)
    g=p.operator(a)[0].ravel()[p.index].imag*1.e22
    # Check the negative-hemisphere equations by reflecting their input
    # jets before evaluating in the original positive-hemisphere frame.
    b*=PARITY[None,None,:]
    b[:,[2,4]]*=-1
    reflected=p.operator(b)[0].ravel()[p.index].imag*1.e22
    t=full(p,pair,p.z[:1],p.quad)
    G,h,_=metric(p.s,p.z[0]+0*p.quad,p.quad,t)
    spins=np.einsum('ij,i->j',spin_density(G[0],G[1],h[0]),p.wt).imag*1.e22
    ref=np.r_[g,spins[1]]
    lhs=np.einsum('ij,j->i',A,r)
    err=max(np.max(abs(lhs-ref)/(1+abs(ref))),np.max(abs(g+reflected)/(1+abs(g))),abs(spins[0]))
    assert err<1.e-6, err
    return err


def run():
    rows=[]
    for tau,d in DEPTH.items():
        for i,state in enumerate(load(tau)):
            p=Balanced(tau,22,6,d)
            for n,m in ((22,6),(32,8)):
                if n!=22:
                    p,state=refine(p,state,n,m,power=3)
                A=odd_matrix(p,state[0])
                err=test(p,state[0],A)
                lu,piv=lu_factor(A)
                sign=(-1)**np.count_nonzero(piv!=np.arange(len(piv)))*np.prod(np.sign(lu.diagonal()))
                eye=np.eye(len(A))
                inverse=lu_solve((lu,piv),eye)
                invnorm=np.linalg.norm(inverse,np.inf)
                defect=np.linalg.norm(dgemm(1.,A,inverse)-eye,np.inf)
                assert np.isfinite(invnorm) and defect<1.e-4
                print(tau,i,n,int(sign),'inv %.4g error %.3g defect %.3g'%(invnorm,err,defect),flush=True)
                rows.append(dict(tau=tau,depth=d,root=i,radial=n,angular=m,sign=int(sign),
                                 inverse_inf=invnorm,directional_error=err,defect_inf=defect))
    with (HERE/'hunt_odd.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        w.writeheader()
        w.writerows(rows)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
