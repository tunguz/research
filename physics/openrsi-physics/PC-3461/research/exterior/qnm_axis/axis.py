"""Biaxial imaginary frequency tests in the real growth parameter sigma."""
from pathlib import Path
import sys
import numpy as np
from scipy import linalg
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'qnm'))
from panels import Multi, Grid, Background


def partition(n):
    # Piecewise resolution down to 2e-4 in the compact coordinate.
    z=[0.,.0002,.00075,.0025,.008,.025,.076,.18,.37,.62,.83,1.]
    return Grid(z,[n]*(len(z)-2)+[n+3])


class Axis(Multi):
    def __init__(self,tau,n,degrees,scale=4.,degree=None,trace_fix=0.,mesh=None):
        g=mesh or partition(n)
        g.z=g.z.real
        self.scale=scale
        super().__init__(Background(tau,scale=scale,degree=degree),g,tuple(degrees),trace_fix=trace_fix)

    def prep(self):
        self.parts=[]
        d=self.d
        for j,part in enumerate(self.grid.sections):
            size=part.stop-part.start
            left,right=int(j>0),int(j<len(self.grid.sections)-1)
            ix=np.arange(left,size-right)
            end=np.r_[[0]*left,[size-1]*right].astype(int)
            normal=self.grid.D[j][0][end].copy()
            if left:
                normal[0]*=-1
            G,J,K,T,V=[b[part][ix] for b in self.ops]
            D,DD=self.grid.D[j]
            def make(Q,P,U):
                Y=np.eye(size)[ix,None,:,None]*Q[:,:,None,:]
                Y+=D[ix,None,:,None]*P[:,:,None,:]
                if U is not None:
                    Y+=DD[ix,None,:,None]*U[:,:,None,:]
                return Y[:,:,np.r_[ix,end],:].reshape((len(ix)*d,size*d))
            A=make(G,J,K)
            B=self.bg.clock*make(T,V,None)
            slot=slice((j-left)*d,(j+right)*d)
            self.parts.append((slot,ix+part.start,A,B,normal[:,ix],normal[:,end]))

    def dense(self):
        m=self.n*self.d
        P=np.zeros((m,m))
        Q=np.zeros((m,m))
        def ids(ix):
            return ((ix[:,None]*self.d)+np.arange(self.d)).ravel()
        wall=ids(self.grid.inter)
        for slot,ix,A,B,U,L in self.parts:
            local=ids(ix)
            cols=np.r_[local,wall[slot]]
            P[np.ix_(local,cols)]=A
            Q[np.ix_(local,cols)]=B
            P[np.ix_(wall[slot],cols)]+=np.kron(np.hstack([U,L]),np.eye(self.d))
        return P,Q

    def balance(self,amp):
        f=np.array([amp,.25/amp,1.,1.,1.])
        self.factor=np.array([f[a]*f[b] for _,_,(a,b) in self.labels])
        self.ops=[o*self.factor[None,:,None]/self.factor[None,None,:] for o in self.ops]

    def signs(self,gamma,return_wall=False):
        d=self.d
        W=np.zeros((len(self.grid.inter)*d,)*2)
        sign,logdet=1,0.
        blocks=[]
        def factor(A):
            nonlocal sign,logdet
            lu,piv=linalg.lu_factor(np.asfortranarray(A),overwrite_a=True,check_finite=False)
            piv_neg=np.count_nonzero(piv!=np.arange(len(piv)))
            diagonal=np.diag(lu)
            sign*=(-1)**(piv_neg+np.count_nonzero(diagonal<0))
            logdet+=np.log(abs(diagonal)).sum()
            return lu,piv
        for slot,ix,A,B,U,L in self.parts:
            C=A+gamma*B
            m=len(ix)*d
            F=factor(C[:,:m])
            Y=linalg.lu_solve(F,C[:,m:],check_finite=False)
            if return_wall:
                blocks.append((slot,ix,Y))
            W[slot,slot]+=np.kron(L,np.eye(d))-np.einsum('ij,jkl->ikl',U,Y.reshape(len(ix),d,-1)).reshape(len(L)*d,-1)
        if return_wall:
            return W,blocks
        factor(W)
        return sign,logdet


