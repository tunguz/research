"""Biaxial gravitational frequency pencil in an advanced Gaussian-null chart."""
import sys
from pathlib import Path
from scipy.linalg.blas import get_blas_funcs
import numpy as np
import numpy.polynomial.chebyshev as ch
from scipy import linalg
from scipy.special import roots_legendre
from scipy.sparse.linalg import LinearOperator, eigs

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/f) for f in ('qnm_ingoing','finite')]
from gnc import Background
import tensor_wave as tw
from tensor_wave import a,b,unpack

# The wave kernel uses (v,psi,phi,z,mu) internally.
perm=[0,3,4,1,2]
iperm=np.argsort(perm)
sq=np.sqrt(2.)
eins=np.einsum


def basis(x,degrees,weights=None):
    """Angular jets of tensor harmonics and the dual quadrature projector."""
    from numpy.polynomial import Legendre,Polynomial
    n=len(x)
    q=Polynomial([1.,0.,-1.])
    u=Polynomial([0.,1.])
    # A term is a polynomial times q^m for integer or half integer m.
    def jet(p,m):
        out=[]
        for k in range(3):
            out.append(p(x)*q(x)**m)
            p=p.deriv()*q+m*p*q.deriv()
            m-=1
        return np.array(out)
    # coframe (dv,dz,eta,dmu/sqrt(q),sqrt(q)*dphi) in kernel order
    frame=[[(0,1.,0)],[(3,1.,0)],[(1,1.,0),(2,u*.5,0)],
           [(4,1.,-.5)],[(2,1.,.5)]]
    E=np.zeros((n,5,5))
    for k,terms in enumerate(frame):
        for i,w,m in terms:
            E[:,k,i]=(w(x) if callable(w) else w)*q(x)**m
    ei=np.linalg.inv(E)
    cols=[]
    labels=[]
    for j in degrees:
        pj=Legendre.basis(j).convert(kind=Polynomial)
        for spin in range(min(j,2)+1):
            norm=2/(2*j+1)
            for k in range(spin):
                norm*=(j-k)*(j+k+1)
            poly=pj.deriv(spin)/np.sqrt(norm)
            if spin==0:
                forms=[[(i,k,1. if i==k else 1/sq)] for i in range(3) for k in range(i,3)]
                forms+=[[(3,3,1/sq),(4,4,1/sq)]]
            elif spin==1:
                forms=[[(i,k,1/sq)] for i in range(3) for k in (3,4)]
            else:
                forms=[[(3,3,1/sq),(4,4,-1/sq)],[(3,4,1/sq)]]
            for form in forms:
                H=np.zeros((3,n,5,5))
                for i,k,w in form:
                    for r,t in ([(i,k)] if i==k else [(i,k),(k,i)]):
                        for l,coef,m in frame[r]:
                            for h,coef2,m2 in frame[t]:
                                H[:,:,l,h]+=jet(poly*coef*coef2*w,spin/2+m+m2)
                cols.append(H[:,: ,a,b])
                labels.append((j,spin,form[0][:2]))
    Y=np.stack(cols,axis=-1)
    if weights is None:
        return Y
    inv=ei@ei.swapaxes(-1,-2)
    dual=eins('nij,njkd->nikd',inv,Y[0][:,unpack])
    dual=eins('nikd,nkj->nijd',dual,inv)
    proj=dual[:,a,b]*(1+(a!=b))[None,:,None]*weights[:,None,None]
    d=len(cols)
    assert np.max(abs(eins('nai,naj->ij',proj,Y[0])-np.eye(d)))<1.e-8
    return Y,proj,labels


def coefficient_jets(bg,z,mu):
    """Use the physical kernel in a pointwise frozen frame scaled by w=1-z."""
    g,d,dd=bg.jet(z,mu,compact=True)
    g,d,dd=[A.reshape((-1,)+(5,)*j) for A,j in zip((g,d,dd),(2,3,4))]
    w=np.repeat(1-z,len(mu))
    dd=dd*w[:,None,None,None,None]**2
    dw=d*w[:,None,None,None]
    dd[:,1]+=2*dw
    dd[:,:,1]+=2*dw
    dd[:,1,1]+=6*g
    d=dw.copy()
    d[:,1]+=2*g
    def swap(x):
        for i in range(1,x.ndim):
            x=np.take(x,perm,axis=i)
        return x
    return tuple(map(swap,(g,d,dd)))


def radial_blocks(bg,z,degrees,nq,trace_fix=0.,Kpsi=0,angular=basis):
    """Project the reduced wave equation for h=w² H. Last pair multiplies -i omega_v."""
    x,weights=roots_legendre(nq)
    (Y,Ym,Ymm),P,labels=angular(x,degrees,weights)
    r,d=len(z),len(labels)
    g,dg,ddg=coefficient_jets(bg,z,x)
    C,I,A=tw.blocks(g,dg,ddg,check=False,hopf=bool(Kpsi))
    if Kpsi:
        # Replace w partial_psi by 2 i Kpsi w, including mixed principal terms.
        shift=2j*Kpsi*np.repeat(1-z,nq)
        C=C.astype(complex,copy=False)
        C[:,0]+=shift[:,None,None]*C[:,4]+(shift**2*I[:,1,1])[:,None,None]*np.eye(15)
        for k,q in enumerate((0,3,4),1):
            C[:,k]+=(2*shift*I[:,1,q])[:,None,None]*np.eye(15)
        C=C[:,:4]
    assert np.max(abs(I[:,0,0]))<1.e-9
    # trace term changes only the spectrum of trace-violating perturbations
    if trace_fix:
        C[:,0]+=trace_fix*g[:,a,b,None]*I[:,None,a,b]*(1+(a!=b))
    C=C.reshape(r,nq,4,15,15)
    I=I.reshape(r,nq,5,5)
    gemm=get_blas_funcs('gemm',(C,))
    left=P.reshape(-1,d).T.astype(C.dtype)
    def project(D,S):
        tmp=eins('rnkl,nlj->rnkj',D,S)
        return np.stack([gemm(1,left,row.reshape(-1,d)) for row in tmp])
    def mult(arr,S):
        angular=eins('nki,nkj->nij',P,S).reshape(nq,-1).astype(C.dtype)
        return gemm(1,arr,angular).reshape(r,d,d)
    w=(1-z)[:,None,None]
    K=mult(I[:,:,3,3],Y)
    J=project(C[:,:,2],Y)-4*K+2*w*mult(I[:,:,3,4],Ym)
    G=(project(C[:,:,0]-2*C[:,:,2],Y)+2*K+
       w*(project(C[:,:,3],Ym)-4*mult(I[:,:,3,4],Ym))+w**2*mult(I[:,:,4,4],Ymm))
    V=mult(I[:,:,0,3],Y)
    T=project(C[:,:,1],Y)-4*V+2*w*mult(I[:,:,0,4],Ym)
    return (G,w*J,w*w*K,w*T,2*w*w*V),labels


def radial(n):
    # Lower Radau (includes z=0), in increasing order.
    z=np.sin(np.arange(n)*np.pi/(2*n-1))**2
    eye=np.eye(n)
    base=ch.chebvander(2*z-1,n-1)
    inv=linalg.inv(base)
    def D(k):
        return eins('ij,jk,kl->il',base[:,:n-k],ch.chebder(eye,k,scl=2,axis=0),inv)
    return z, D(1), D(2),inv


class Pencil:
    def __init__(self,bg,n,degrees=(0,),nq=None,trace_fix=0.):
        z,D,DD,inv=radial(n)
        self.bg,self.degrees,self.n,self.z=bg,degrees,n,z
        self.inv=inv
        self.nq=nq or max(10,2*max(degrees)+9)
        v,self.labels=radial_blocks(bg,z,degrees,self.nq,trace_fix)
        G,J,K,T,V=v
        d=self.d=len(self.labels)
        def assemble(*blocks):
            y=np.zeros((n,d,n,d),dtype=G.dtype)
            for M,R in zip(blocks,(np.eye(n),D,DD)):
                y+=eins('iab,ij->iajb',M,R)
            return y.reshape(n*d,n*d)
        self.A=assemble(G,J,K)
        self.B=assemble(T,V)*(-1j*bg.clock)

    def all(self):
        om,v=linalg.eig(self.A,-self.B,check_finite=False)
        return om,v

    def near(self,target,k=4):
        mat=self.A+target*self.B
        lu=linalg.lu_factor(mat,overwrite_a=True,check_finite=False)
        def apply(u):
            b=eins('ij,j->i',self.B,u)
            return -linalg.lu_solve(lu,b,check_finite=False)
        v=np.random.default_rng(211).standard_normal(len(mat))
        mu,Y=eigs(LinearOperator(mat.shape,matvec=apply,dtype=complex),k=k,
                  ncv=max(14,k+4),v0=v,tol=1.e-10)
        return target+1/mu,Y

    def mode(self,om,vector):
        return Mode(self.bg,self.degrees,om,eins('ij,jk->ik',self.inv,vector.reshape(self.n,self.d)))


class Mode:
    def __init__(self,bg,degrees,om,coefs):
        self.bg,self.degrees,self.om,self.omega=bg,degrees,om,om*bg.clock
        self.c=coefs
        self.c/=self.c.flat[abs(self.c).argmax()]

    def radial_jet(self,z):
        return [eins('ij,jk->ik',ch.chebvander(2*z-1,len(self.c)-j-1),ch.chebder(self.c,j,scl=2,axis=0))
                for j in range(3)]

    angular=staticmethod(basis)

    def jet(self,z,mu,scaled=False):
        z,mu=map(np.atleast_1d,(z,mu))
        Y=self.angular(mu,self.degrees)
        rc=self.radial_jet(z)
        if not scaled:
            w=1-z[:,None]
            R,S,T=rc
            rc=[w*w*R,w*w*S-2*w*R,w*w*T-4*w*S+2*R]
        def field(i,j):
            h=eins('rk,nak->rna',rc[i],Y[j])[:,:,unpack]
            return h[:,:,iperm,:][:,:,:,iperm]
        g=field(0,0)
        d=np.zeros(g.shape[:2]+(5,)*3,complex)
        dd=np.zeros(g.shape[:2]+(5,)*4,complex)
        d[:,:,0]=-1j*self.omega*g
        d[:,:,1]=field(1,0)
        d[:,:,2]=field(0,1)
        dd[:,:,0]=dd[:,:,:,0]=-1j*self.omega*d
        dd[:,:,1,1]=field(2,0)
        dd[:,:,1,2]=dd[:,:,2,1]=field(1,1)
        dd[:,:,2,2]=field(0,2)
        return g,d,dd
