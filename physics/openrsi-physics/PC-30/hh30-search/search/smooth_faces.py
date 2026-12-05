"""Optimize the curvature costs of one-step rectangles using smooth costs and secant derivatives."""
import argparse,pickle,warnings
from pathlib import Path
import numpy as np
from scipy.optimize import minimize,OptimizeWarning
from transport_cost import Prices,restore
from scatter import geom,endpoints

class Smooth:
    def __init__(self,C,capacity,eps):
        self.C=C;self.capacity=capacity;self.eps=eps;self.n=len(C.ids);self.e=len(C.ii)
    def vals(self,v):
        c=self.C;raw=c.signed(v)/self.capacity[None,:,None]
        cost=.5*(raw+np.sqrt(raw**2+self.eps**2))
        g=c.constraints(v)
        return cost.sum(axis=2),g
    def jac(self,v):
        c=self.C;n=self.n;e=self.e;H=np.zeros((2,2*n));A=np.zeros((len(c.constraints(v)),2*n));ep=4e-7
        for parity in [0,1]:
            sel=np.arange(parity,n,2);ix=c.ids[sel]-c.ii[0]
            for k in [0,1]:
                var=2*sel+k;z=v.copy();z[var]+=ep;u,f=self.vals(z)
                z[var]-=2*ep;l,b=self.vals(z)
                h=(u-l)[c.ii]/(2*ep);a=(f-b)/(2*ep)
                H[:,var]=(h[ix]+h[ix-1]).T
                for col,i,ind in zip(var,ix,sel):
                    q=np.arange(6*(i-1),6*(i+1));q=np.r_[q,q+6*e,12*e+ind];A[q,col]=a[q]
        return H,A
    def fit(self,v,rounds):
        for rr in range(rounds):
            self.C.adjust(v);dd,gg=self.vals(v);tot=dd.sum(axis=0)
            _,J=self.jac(v);active=np.max(abs(J),axis=1)>1e-9
            target=np.full(len(gg),2.7e-6);target[12*self.e:]=.001
            keep=active
            x0=np.r_[v,tot.max()+1e-6]
            print('SLSQP',rr,'start relative costs',tot,'min',min(gg),flush=True)
            def con(x):
                h,g=self.vals(x[:-1]);return np.r_[g[keep]-target[keep],x[-1]-h.sum(axis=0)]
            def cj(x):
                h,j=self.jac(x[:-1]);A=np.vstack((j[keep],-h));return np.column_stack((A,np.r_[np.zeros(keep.sum()),1.,1.]))
            # An epigraph allows both signed corner budgets to stay feasible.
            bd=[(max(2.e-6,w-.22),min(np.pi-2.e-6,w+.22)) for w in v]+[(0.,10.)]
            fun=lambda x:x[-1]
            jac=np.r_[np.zeros(len(v)),1.]
            res=minimize(fun,x0,jac=lambda x:jac,method='SLSQP',constraints=[dict(type='ineq',fun=con,jac=cj)],bounds=bd,options={'ftol':2e-11,'maxiter':110})
            v1=res.x[:-1];self.C.adjust(v1);hh,gg=self.vals(v1)
            print('end',res.message,res.nit,'relative costs',hh.sum(axis=0),'actual margin',gg.min(),flush=True)
            if not np.isfinite(v1).all() or gg.min()<-.005 or hh.sum(axis=0).max()>1.02*tot.max():break
            v=v1
            if res.nit<6:break
        return restore(self.C,v)

if __name__=='__main__':
    p=argparse.ArgumentParser();[p.add_argument(f) for f in ['geo','datum','pre','out']];p.add_argument('--r',type=int,default=21);p.add_argument('--rounds',type=int,default=3);p.add_argument('--weights',nargs=4,type=float);a=p.parse_args()
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    g,d,pre=[pickle.load(open(f,'rb')) for f in [a.geo,a.datum,a.pre]]
    l,K,A,ph,_=geom(d);lo,hi,*_=endpoints(l,K,A,ph,np.array([101,98]),0);cap=(hi-lo) if not a.weights else np.array(a.weights).reshape(2,2)
    for j in [0,1]:
        C=Prices(g,d,pre,j,a.r,256);ss=Smooth(C,cap[j],2.e-6);v=ss.fit(C.base[C.ids].ravel().copy(),a.rounds);C.assign(v,pre,j)
        print('final cost',j,np.maximum(0,C.signed(v)).sum(axis=(0,2)),'available',cap[j],flush=True)
        pickle.dump(pre,open(a.out,'wb'))
