"""Optimize the two face directions separately at every central window of a global leg."""
import argparse,pickle,warnings
import numpy as np
from scipy.optimize import minimize,OptimizeWarning
from anglefit import hess
from variant import raw
from qmap import fl,mp,coordinates
from hh import Map
from diagonal import vectors
from scatter import geom

class Directions:
    def __init__(self,data,datum,pre,j,radius,k):
        cuts=pre[2];l,r=cuts[j];m=len(data['arcs'][j])//2;self.m=m-l
        offset=len(cuts)+sum(b-a+1 for a,b in cuts[:j]);self.off=offset
        self.arc=data['arcs'][j][l:r+1];self.nodes=pre[0][offset:offset+r-l+1];self.amp=np.mean(abs(geom(datum)[2]));self.ll=np.log(geom(datum)[0]);self.k=k
        d=fl([a['d'] for a in self.arc]);n=fl([a['n'] for a in self.arc]);self.d=d;self.chi=np.sign(self.det(d,n));self.dl=np.linalg.norm(d,axis=1);self.ex=d/self.dl[:,None];self.ey=self.ex[:,::-1]*[-1,1]*self.chi[:,None]
        self.base=self.angles(self.nodes);self.ids=np.arange(max(1,self.m-radius),min(len(d)-1,self.m+radius+1));self.ii=np.arange(self.ids[0]-1,self.ids[-1]+1);self.sl=self.ii
        P=Map(float(data['E']));self.P=P
        ps=fl([[a['plus'],a['minus']] for a in self.arc]);self.ps=ps
        self.H=np.array([[hess(P,q) for q in row] for row in ps[:-1]]);self.K=np.array([[hess(P.inverse,q) for q in row] for row in ps[1:]])
        self.J=np.array([[P(q,True)[1] for q in row] for row in ps[:-1]]);self.R=np.array([[P.inverse(q,True)[1] for q in row] for row in ps[1:]])
        self.tan=np.empty_like(ps);self.tan[1:-1]=(ps[2:]-ps[:-2])/2;self.tan[0]=ps[1]-ps[0];self.tan[-1]=ps[-1]-ps[-2]
        self.Fcorr=np.zeros((len(d)-1,2,3,2,2));self.Rcorr=np.zeros_like(self.Fcorr)
    @staticmethod
    def det(a,b):return a[...,0]*b[...,1]-a[...,1]*b[...,0]
    def angles(self,nodes):
        u,s=[fl([z[key] for z in nodes]) for key in ['u','s']];
        def angle(v):return np.arctan2((v*self.ey).sum(axis=1),(v*self.ex).sum(axis=1))%np.pi
        return np.column_stack([angle(u),angle(-s)])
    def vec(self,v):
        th=self.base.copy();th[self.ids]=v.reshape(-1,2);b,a=th.T
        def unit(t):return self.ex*np.cos(t[:,None])+self.ey*np.sin(t[:,None]);
        db=unit(b);da=unit(a);w=self.dl*np.sin(a)/np.maximum(np.sin(a-b),1e-7);u=db*w[:,None];s=self.d-u
        return th,db,da,u,s
    def jacobians(self,u,s,models=True):
        sg=np.array([1.,-1.]);t=np.array([0.,.5,1.]);
        ef=s[:-1,None,:]*(-2*sg[None,:,None]);eb=u[1:,None,:]*(-2*sg[None,:,None]);
        f=self.J[:,:,None]+np.einsum('isabc,isc,t->istab',self.H,ef,t)+self.Fcorr
        b=self.R[:,:,None]+np.einsum('isabc,isc,t->istab',self.K,eb,t)+self.Rcorr
        return f,b
    def adjust(self,v):
        _,_,_,u,s=self.vec(v);f,b=self.jacobians(u,s);P=self.P
        for i in self.ii:
            for k,sg in enumerate([1.,-1.]):
                for j,t in enumerate([0,.5,1]):
                    self.Fcorr[i,k,j]+=P(self.ps[i,k]-2*sg*t*s[i],True)[1]-f[i,k,j]
                    self.Rcorr[i,k,j]+=P.inverse(self.ps[i+1,k]-2*sg*t*u[i+1],True)[1]-b[i,k,j]
    def constraints(self,v):
        th,b,a,u,s=self.vec(v);ix=self.ii;F,R=self.jacobians(u,s)
        x=self.det(np.einsum('istab,ib->ista',F[ix],a[ix]),a[ix+1,None,None])*self.chi[ix,None,None]
        y=self.det(b[ix,None,None],np.einsum('istab,ib->ista',R[ix],b[ix+1]))*self.chi[ix,None,None]
        return np.r_[x.ravel(),y.ravel(),(th[self.ids,1]-th[self.ids,0])-.025]
    def cost(self,v,allsteps=False):
        _,b,a,u,s=self.vec(v);sig=np.array([1.,-1.]);V=np.linalg.inv(np.stack([u[1:],s[1:]],axis=2))
        def deriv(z,idx,sg):
            h=np.einsum('ia,isabc,ib,ic->is',V[:,idx],self.H,z[:-1],z[:-1])*sg*sig
            return np.maximum(0,h)+.008*abs(h)
        ca=deriv(s,0,1);cb=deriv(u,1,-1);vec=u[1:,None,:]*ca[:,:,None]-s[1:,None,:]*cb[:,:,None]
        p=abs(self.det(self.tan[1:],vec))/(2*(self.k*1024)**2*self.amp*self.ll)
        return p if allsteps else p.sum(axis=0)
    def run(self,iters,rounds,weights=None):
        v=self.base[self.ids].ravel().copy();self.adjust(v);initial=self.cost(v);print('arc cost before',initial,'smallest angular margin',self.constraints(v).min(),flush=True)
        lo=np.full(len(v),1.e-7);hi=np.full(len(v),np.pi-1.e-7);base=v.copy()
        for it in range(rounds):
            cv=self.constraints(v);target=np.minimum(np.maximum(cv*.45,3.e-7),.0007);target[-len(self.ids):]=np.minimum(np.maximum(cv[-len(self.ids):]*.4,0.),.10)
            denom=initial.max() if weights is None else np.asarray(weights);
            def objective(z):
                prices=self.cost(z)/denom;m=prices.max();return m+.20*prices.sum()+.00015*np.sum((z-base)**2)
            sol=minimize(objective,v,method='SLSQP',bounds=list(zip(lo,hi)),constraints=[dict(type='ineq',fun=lambda z:self.constraints(z)-target)],options={'maxiter':iters,'ftol':1e-8,'disp':False})
            cand=sol.x;cv=self.constraints(cand);cc=self.cost(cand)
            if cv.min()>=-5e-6 and cc.max()<1.025*self.cost(v).max():v=cand
            self.adjust(v);print('opt round',it,'cost',self.cost(v),'actual angular margin',self.constraints(v).min(),'iterations',sol.nit,sol.message,flush=True)
        return v
    def assign(self,v,pre,j):
        _,b,a,u,s=self.vec(v);A,B=pre[3][j]
        for i in self.ids:
            ar=self.arc[i];mat=fl(ar['M']);av=np.linalg.solve(mat,a[i]);bv=np.linalg.solve(mat,b[i]);A[i]=-av[0]/av[1];B[i]=bv[0]/bv[1];uu,ss=vectors(ar,A[i],B[i]);pre[0][self.off+i]={'c':ar['c'],'u':uu,'s':ss}

if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    p=argparse.ArgumentParser();p.add_argument('data');p.add_argument('datum');p.add_argument('out');p.add_argument('--shapes',type=float,nargs=6,default=[1.15,2.4,-5,1.465,3.468,-6]);p.add_argument('--weights',nargs=4,type=float);p.add_argument('--radius',type=int,default=13);p.add_argument('--iters',type=int,default=120);p.add_argument('--rounds',type=int,default=2);p.add_argument('--k',type=int,default=180);a=p.parse_args();g,d=[pickle.load(open(k,'rb')) for k in [a.data,a.datum]];pre=raw(g,np.array(a.shapes).reshape(2,3));
    for j in [0,1]:
        C=Directions(g,d,pre,j,a.radius,a.k);v=C.run(a.iters,a.rounds,a.weights[2*j:2*j+2] if a.weights else None);C.assign(v,pre,j);pickle.dump(pre,open(a.out,'wb'))
