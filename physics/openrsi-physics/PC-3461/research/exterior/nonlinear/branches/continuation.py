"""Pseudo-arclength continuation with depth as an additional unknown."""
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import solve
PARENT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PARENT))
from balanced import Balanced
from numpy.polynomial.legendre import leggauss, legvander
from solve import sample


def encode(p, data):
    y,a,w=data
    return np.r_[y[p.part][p.active], np.exp(a), w, p.depth]


def decode(p, state):
    y=p.initial.copy()
    y[p.part][p.active]=state[:-3]
    a=np.log(state[-3])
    p.correct(y,a,state[-2])
    return y,a,state[-2]


def geometry(p, state, detailed=False):
    y,a,w=decode(p,state)
    p.factor=np.exp(a)
    p.omega=w
    u,v=leggauss(2*p.m+6)
    _,_,k,l=p.gap(y,u)
    H=legvander(u,8)[:,::2]
    coeff=np.einsum('ni,n,n->i',H,v,k[:,1,1])*(.5+2*np.arange(5))
    rms=np.sqrt(.5*v@(np.sum(k*k,axis=(1,2))+l*l))
    stats=p.stats(y) if detailed else {}
    return dict(depth=p.depth,clock=p.factor,omega=w,rms=rms,
                **{f'b{i*2}':c for i,c in enumerate(coeff)},**stats)


class Arc:
    def __init__(self,tau,n=22,m=6,power=3):
        self.tau,self.n,self.m,self.power=tau,n,m,power
        p=self.problem(6.)
        scales=np.ones_like(p.initial)
        # The raw clock and shift have very different numerical scales.
        # Give the axial norms additional weight to resolve shape changes.
        scales[:]=[1,10,1,1,10,2,10,1,1]
        self.scale=np.r_[scales[p.part][p.active]/np.sqrt(n*m),1.,1.e3,1.]

    def problem(self,depth):
        return Balanced(self.tau,self.n,self.m,depth,ref_power=self.power)

    def residual(self,p,x):
        y=decode(p,x)[0]
        r=p.operator(p.jet(y))[0]
        return np.r_[r.ravel()[p.index],p.constraints(y)]

    def linearize(self,p,x):
        """All field and scalar derivatives except depth by complex step."""
        y,a,w=decode(p,x)
        f=p.jet(y)
        r,I=p.operator(f)
        c,grad=p.constraints(y,True)
        g=np.r_[r.ravel()[p.index],c]
        mat=np.empty((len(x),len(x)),order='F')
        mat[:-3,:-3]=p.jac(f,I)
        mat[-3:-1,:-3]=grad[:,p.index]
        for j in (-3,-2):
            u=x.astype(complex)
            u[j]+=1.e-24j
            b=y.astype(complex)
            p.correct(b,np.log(u[-3]),u[-2])
            mat[:-3,j]=p.operator(p.jet(b))[0].ravel()[p.index].imag*1.e24
            mat[-3:-1,j]=np.einsum('ij,j->i',grad,b.imag.ravel()*1.e24)
        h=4.e-5
        mat[:-1,-1]=(self.residual(self.problem(x[-1]+h),x)
                    -self.residual(self.problem(x[-1]-h),x))/(2*h)
        return g,mat

    def dot(self,x,y):
        return np.dot(x*self.scale,y*self.scale)

    def norm(self,x):
        return np.sqrt(self.dot(x,x))

    def tangent(self,x,prior):
        p=self.problem(x[-1])
        g,mat=self.linearize(p,x)
        mat[-1]=prior*self.scale**2
        e=np.zeros_like(x)
        e[-1]=1
        t=solve(mat,e,overwrite_a=True)
        return t/self.norm(t)

    def correct(self,x0,tangent,h,maxit=8):
        """Correct a predictor onto F=0 on its normal hyperplane."""
        pred=x0+h*tangent
        x=pred.copy()
        for k in range(maxit+1):
            if x[-3]<=0 or self.norm(x-pred)>h*.65:
                return None
            p=self.problem(x[-1])
            g,A=self.linearize(p,x)
            A[-1]=tangent*self.scale**2
            err=self.dot(x-pred,tangent)
            if max(abs(g[:-2]))<8.e-8 and max(abs(g[-2:]))<8.e-10 and abs(err)<1.e-10:
                e=np.zeros_like(x)
                e[-1]=1
                t=solve(A,e,overwrite_a=True)
                t=t/self.norm(t)
                if self.dot(t,tangent)<.82:
                    return None
                return x,t,k,p
            if k==maxit:
                return None
            step=solve(A,np.r_[-g,-err],overwrite_a=True)
            if not np.all(np.isfinite(step)):
                return None
            x+=step

    def steps(self,x,orientation,maximum=.08,count=60,minimum=.0001):
        prev=np.zeros_like(x)
        prev[-1]=orientation
        t=self.tangent(x,prev)
        h=maximum
        yield x,t,self.problem(x[-1]),0
        for _ in range(count):
            ans=self.correct(x,t,h)
            if ans is None:
                h*=.5
                if h<minimum:
                    raise RuntimeError('minimum continuation step')
                continue
            y,nt,nit,p=ans
            yield y,nt,p,nit
            d=self.dot(t,nt)
            if d<.96 or nit>=6:
                h*=.65
            elif d>.992 and nit<=4:
                h=min(maximum,h*1.35)
            x,t=y,nt


def load_seed(tau,n,m,depth=6.,power=3):
    name='outer_'+('plus4' if tau==4 else 'minus6')+'.npz'
    with np.load(PARENT/name,allow_pickle=False) as f:
        p=Balanced(tau,n,m,depth,ref_power=power)
        v=sample(f['z'],f['mu'],p.z,p.u,f['fields'])[:,0].reshape(p.initial.shape)
        sol=p.balance((v,float(f['log_clock']),float(f['omega_relative'])))
    return encode(p,sol)


def print_point(i,x,t,p,nit):
    g=geometry(p,x)
    print('%3d %9.6f %+.5f %9.6f %+.6f %+.6f %.6f %d' %
          (i,p.depth,t[-1],g['clock'],g['b2'],g['b4'],g['rms'],nit),flush=True)


def turn(arc,x,orientation,verbose=False):
    """Solve F=0, D'=0 by bordered iteration. No determinant evaluation.

    Normalize the curve direction by the previous tangent. Estimate
    D'' from the second directional derivative of the equations, then
    take the stationary-point correction along the tangent.
    """
    axis=orientation/arc.norm(orientation)
    for k in range(12):
        p=arc.problem(x[-1])
        g,A=arc.linearize(p,x)
        A[-1]=axis*arc.scale**2
        from scipy.linalg import lu_factor,lu_solve
        fact=lu_factor(A,overwrite_a=True)
        correction,t=lu_solve(fact,np.column_stack((np.r_[-g,0.],np.r_[g*0.,1.]))).T
        t=t/arc.norm(t)
        def curvature(h):
            diff=(arc.residual(arc.problem(x[-1]+h*t[-1]),x+h*t)
                  +arc.residual(arc.problem(x[-1]-h*t[-1]),x-h*t)-2*g)/(h*h)
            return lu_solve(fact,np.r_[-diff,0.])[-1]*arc.dot(t,axis)
        c=curvature(.0005)
        if verbose:
            print(k,'depth',x[-1],'tangent',t[-1],'curvature',c,'error',abs(g).max(),flush=True)
        if abs(t[-1])<2.e-7 and arc.norm(correction)<2.e-7:
            # Polish at fixed depth. Recomputing the high-order wall at
            # each new floating-point D otherwise reintroduces small errors
            # amplified by collocation differentiation near the axes.
            v=x.copy()
            for j in range(3):
                residual=arc.residual(p,v)
                if abs(residual).max()<1.e-7 and abs(residual[-2:]).max()<1.e-9:
                    break
                w=lu_solve(fact,np.r_[-residual,0.])
                v[:-1]+=w[:-1]
            if abs(residual).max()<1.e-7 and abs(residual[-2:]).max()<1.e-9:
                assert arc.norm(v-x)<1.e-6
                second=curvature(.00025)
                assert abs(c-second)<.002*abs(c) and c>1.
                return v,t,p,second
            if verbose: print('polish',abs(residual).max())
        if c<=0 or abs(t[-1]/c)>.05:
            raise RuntimeError('fold predictor too distant')
        x=x+correction-(t[-1]/c)*t
        axis=t
    raise RuntimeError('no convergence to fold')


def project(old,new,x,t):
    """Transfer state and tangent between grids at a stationary depth."""
    q=old.problem(x[-1])
    p=new.problem(x[-1])
    def resample(v):
        y,a,w=decode(q,v)
        u=sample(q.z,q.u,p.z,p.u,y)[:,0].reshape(p.initial.shape)
        return encode(p,(u,a,w))
    return resample(x),(resample(x+.0001*t)-resample(x-.0001*t))/.0002
