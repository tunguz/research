"""Solve also for the clock scale and the common angular velocity.

Two extra equations compare total angular momentum and the average
timelike component of the second fundamental form on the joining cut.
"""
import numpy as np
from scipy import linalg
from numpy.polynomial.legendre import leggauss
from match import Match, cut
from deturck import metric, PARITY
from solve import transform, sample
from gram import spin_density, normalized
from axes import _source


def wall_outputs(s,z,u,f):
    G,h,_=metric(s,z,u,f)
    psi=spin_density(G[0],G[1],h[0])[:,0]
    # K(t_hat,t_hat) = -partial_normal log(lapse).
    Gi=np.linalg.inv(G[0])
    dGi=-Gi[:,None]@G[1]@Gi[:,None]
    Hi=np.linalg.inv(h[0])
    n=Hi[:,:,0]/np.sqrt(Hi[:,0,0,None])
    K=.5*(n*dGi[:,:,0,0]).sum(1)/Gi[:,0,0]
    return np.stack([psi,K],axis=-1)


class Balanced(Match):
    def __init__(self,tau,n,m,depth,ref_power=3,N=12):
        super().__init__(tau,n,m,depth,N=N,ref_power=ref_power)
        self.quad,self.wt=leggauss(2*m+4)
        u=self.quad
        G,B,K,l=cut(*self.inside(u))
        t=normalized(G,np.broadcast_to(np.eye(2),(len(u),2,2)),K,
                     np.zeros((len(u),2,2)))[0][:,0,0]
        self.target=np.array([2*_source()[tau][1]['j_left'], self.wt@t])
        self.index=np.flatnonzero(self.active)
        self.matrix={}
        for p in (1,-1):
            r,b=transform(self.z,self.u,self.z[:1],u,p)
            self.matrix[p]=np.stack([np.kron(r[i],b[j]) for i,j in ((0,0),(1,0),(0,1))])
        self.factor=1.
        self.omega=0.

    def constraints(self,y,gradient=False):
        f=sample(self.z,self.u,self.z[:1],self.quad,y)
        def evaluate(t):
            return wall_outputs(self.s,self.z[0]+0*self.quad,self.quad,t)
        value=self.wt@evaluate(f)-self.target
        if not gradient:
            return value
        g=f.astype(complex)
        grad=np.zeros((2,)+y.shape)
        for i in range(3):
            for j,p in enumerate(PARITY):
                g[:,i,j]+=1.e-24j
                v=evaluate(g).imag*1.e24
                g[:,i,j]-=1.e-24j
                grad[:,:,:,j]+=(np.einsum('ij,jk->ik',v.T*self.wt,self.matrix[p][i])).reshape(2,-1,self.m)
        return value,grad.reshape(2,-1)

    def correct(self,y,alpha,omega):
        y[0,:,3]=self.initial[0,:,3]+2*alpha
        y[0,:,7]=(1+self.initial[0,:,7])*np.exp(alpha)-1
        y[0,:,8]=self.initial[0,:,8]*np.exp(alpha)
        y[-1,:,7]=omega

    def direction(self,y,alpha,omega):
        f=self.jet(y)
        r,I=self.operator(f)
        c,grad=self.constraints(y,True)
        J=self.jac(f,I)
        rhs=np.zeros((len(self.index),3))
        rhs[:,0]=r.ravel()[self.index]
        border=np.zeros((2,2))
        for k in (0,1):
            b=y.astype(complex)
            self.correct(b,alpha+(1.e-24j if k==0 else 0),omega+(1.e-24j if k==1 else 0))
            rhs[:,1+k]=self.operator(self.jet(b))[0].ravel()[self.index].imag*1.e24
            border[:,k]=np.einsum('ij,j->i',grad,b.imag.ravel()*1.e24)
        d=linalg.solve(J,rhs,overwrite_a=True)
        g=np.einsum('ij,jk->ik',grad[:,self.index],d)
        params=linalg.solve(border-g[:,1:],g[:,0]-c)
        dy=np.zeros_like(y)
        dy[self.part][self.active]=-d[:,0]-np.einsum('ij,j->i',d[:,1:],params)
        return dy,params

    def balance(self,old=None,maxit=15,tol=1.e-7,verbose=False,damped=False):
        if old is None:
            y=self.initial.copy()
            alpha=omega=0.
        else:
            prior,alpha,omega=old
            y=self.restart(prior)
            self.correct(y,alpha,omega)
        def errors(U):
            r=self.operator(self.jet(U))[0]
            c=self.constraints(U)
            return max(abs(r).max(),abs(c).max()),np.sqrt((r*r).sum()+(c*c).sum()),c
        for it in range(maxit+1):
            maximum,norm,extra=errors(y)
            if verbose: print(it,maximum,norm,alpha,omega,extra,flush=True)
            if maximum<tol and abs(extra).max()<1.e-9:
                self.factor=np.exp(alpha)
                self.omega=omega
                return y,alpha,omega
            if it==maxit:
                break
            dy,(da,dw)=self.direction(y,alpha,omega)
            if not damped:
                if abs(da)>.8 or abs(dy).max()>3.:
                    raise RuntimeError('excessive correction')
                y+=dy
                alpha+=np.log1p(da)
                omega+=dw
                self.correct(y,alpha,omega)
                continue
            for j in range(14):
                step=.5**j
                new=y+step*dy
                a=alpha+step*da
                w=omega+step*dw
                self.correct(new,a,w)
                if errors(new)[1]<norm:
                    y,alpha,omega=new,a,w
                    break
            else:
                raise RuntimeError(('line search',maximum))
        raise RuntimeError(('no convergence',maximum))
