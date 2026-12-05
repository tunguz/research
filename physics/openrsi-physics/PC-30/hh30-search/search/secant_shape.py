"""Fit the global faces using the displacement from the marked corner along each edge."""
import argparse
import pickle
import warnings
import numpy as np
from scipy.optimize import OptimizeWarning
from flexshape import Directions
from facelp import Program
from qmap import fl

class Secants(Directions):
    def __init__(self,*args,forward=False):
        super().__init__(*args)
        self.forward=forward
    def jacobians(self,u,s,models=True):
        sign=np.array([1.,-1.]);t=np.array([0.,.5,1.])
        es=-s[:-1,None,:]*sign[None,:,None]
        ef=-u[:-1,None,:]*sign[None,:,None] if self.forward else -u[1:,None,:]*sign[None,:,None]
        f=self.J[:,:,None]+np.einsum('isabc,isc,t->istab',self.H,es,t)+self.Fcorr
        K=self.H if self.forward else self.K
        J=self.J if self.forward else self.R
        b=J[:,:,None]+np.einsum('isabc,isc,t->istab',K,ef,t)+self.Rcorr
        return f,b
    def adjust(self,v):
        _,_,_,u,s=self.vec(v);f,b=self.jacobians(u,s);P=self.P
        for i in self.ii:
            for k,sg in enumerate([1.,-1.]):
                for j,t in enumerate([0.,.5,1.]):
                    for kind in [0,1]:
                        back=(kind==1 and not self.forward)
                        fn=P.inverse if back else P
                        ii=i+int(back);z=self.ps[ii,k];delta=-2*sg*t*(u[ii] if kind else s[ii])
                        # Three-point Gaussian quadrature evaluates the mean variation, including at t=0.
                        a=np.sqrt(.6);J=(5*fn(z+(.5-a/2)*delta,True)[1]+8*fn(z+.5*delta,True)[1]+5*fn(z+(.5+a/2)*delta,True)[1])/18 if t else fn(z,True)[1]
                        arr=self.Rcorr if kind else self.Fcorr;current=b if kind else f
                        arr[i,k,j]+=J-current[i,k,j]
    def constraints(self,v):
        if not self.forward:return super().constraints(v)
        th,b,a,u,s=self.vec(v);ix=self.ii;F,K=self.jacobians(u,s)
        x=self.det(np.einsum('istab,ib->ista',F[ix],a[ix]),a[ix+1,None,None])*self.chi[ix,None,None]
        y=self.det(np.einsum('istab,ib->ista',K[ix],b[ix]),b[ix+1,None,None])*self.chi[ix,None,None]
        return np.r_[x.ravel(),y.ravel(),(th[self.ids,1]-th[self.ids,0])-.025]

if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    p=argparse.ArgumentParser()
    for k in ['geometry','datum','init','out']:p.add_argument(k)
    p.add_argument('--weights',type=float,nargs=4,default=[.00255,.002254,.005875,.011505]);p.add_argument('--radius',type=int,default=19);p.add_argument('--iters',type=int,default=220);p.add_argument('--forward',action='store_true')
    p.add_argument('--k',type=int,default=256);args=p.parse_args();g,d,pre=[pickle.load(open(f,'rb')) for f in [args.geometry,args.datum,args.init]]
    for j in [0,1]:
        h=Secants(g,d,pre,j,args.radius,args.k,forward=args.forward)
        x=Program(h,args.weights[2*j:2*j+2]).run(args.iters)
        print('arc',j,'average-slope constraints',h.constraints(x).min(),'total corner cost',h.cost(x),'ratio',h.cost(x)/args.weights[j*2:j*2+2],flush=True)
        h.assign(x,pre,j);pickle.dump(pre,open(args.out,'wb'))
