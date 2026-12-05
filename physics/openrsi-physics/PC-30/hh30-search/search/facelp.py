"""Optimize all central face angles with a local, sparse linearization of their constraints."""
import argparse,pickle,warnings
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
from flexshape import Directions
from variant import raw
class Program:
    def __init__(self,C,weights):
        self.C=C;self.w=np.asarray(weights);self.n=len(C.ids);self.r=len(C.ii);self.pos=C.ids-C.ii[0]
    def values(self,v):
        C=self.C;cost=C.cost(v,True)/self.w
        cs=C.constraints(v);x=cs[:self.r*6].reshape(self.r,6);y=cs[self.r*6:2*self.r*6].reshape(self.r,6)
        return cost.sum(axis=0),cost[C.ii],np.column_stack([x,y]),cs[-self.n:]
    def linear(self,v):
        C=self.C;n=self.n;ne=self.r;total,c,edges,sep=self.values(v)
        H=np.zeros((2,2*n));J=np.zeros((ne,12,2*n));K=np.zeros((n,2*n));ep=3e-7
        for k in (0,1):
            for parity in (0,1):
                ids=np.arange(parity,n,2);var=2*ids+k
                z=v.copy();z[var]+=ep;_,cu,ed,sp=self.values(z);z[var]-=2*ep;_,cl,el,sm=self.values(z)
                dc=(cu-cl)/(2*ep);de=(ed-el)/(2*ep);dd=(sp-sm)/(2*ep)
                for j,col in zip(ids,var):
                    a=self.pos[j];H[:,col]=dc[a-1]+dc[a];J[a-1:a+1,:,col]=de[a-1:a+1];K[j,col]=dd[j]
        return total,np.r_[edges.ravel(),sep],H,np.concatenate((J.reshape(-1,2*n),K))
    def run(self,steps):
        C=self.C;n=self.n;v=C.base[C.ids].ravel().copy();C.adjust(v);cost,_,E,S=self.values(v);tc=np.minimum(np.maximum(E*.04,8e-7),.00006).ravel();ts=np.minimum(np.maximum(S*.20,.006),.05);target=np.r_[tc,ts];trust=.032
        obj=np.zeros(2*n+1);obj[-1]=1;print('initial',cost,'angles',E.min(),flush=True)
        for it in range(steps):
            cost,cs,H,J=self.linear(v);obj[:2*n]=.04*H.sum(axis=0)
            A=np.concatenate([np.column_stack([-J,np.zeros(len(J))]),np.column_stack([H,[-1.,-1.]])])
            b=np.r_[cs-target,-cost];bd=[(max(-trust,1e-7-p),min(trust,np.pi-1e-7-p)) for p in v]+[(0,None)]
            sol=linprog(obj,A_ub=A,b_ub=b,bounds=bd,method='highs',options={'threads':1})
            if not sol.success:
                print('linearization failed',sol.message,flush=True);break
            h=sol.x[:-1];old=cost.max()+.04*cost.sum();best=None
            for al in [1.,.7,.45,.26,.13,.06,.024,.009]:
                z=v+h*al;w,_,ec,ss=self.values(z)
                if np.min(np.r_[ec.ravel(),ss]-target)<-1.e-7:continue
                merit=w.max()+.04*w.sum()
                if merit<old-1e-11 and (best is None or merit<best[0]):best=(merit,z,al)
            if best:
                _,v,al=best
                if al>.6:trust=min(.12,trust*1.22)
                elif al<.16:trust=max(2e-5,trust*.67)
            else:trust*=.50
            if it%9==8 or trust<1.5e-6:
                C.adjust(v);w,_,ec,ss=self.values(v);print('iter',it,'relative costs',w,'actual smallest margin',ec.min(),'radius',trust,flush=True)
                # Rebuild angular reserves around the measured edge derivatives when necessary.
                target[:len(tc)]=np.minimum(tc,np.maximum(2e-7,ec.ravel()*.70))
            if trust<1.5e-6:break
        return v
if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    a=argparse.ArgumentParser();a.add_argument('data');a.add_argument('datum');a.add_argument('out');a.add_argument('--shapes',nargs=6,type=float,required=True);a.add_argument('--weights',nargs=4,type=float,required=True);a.add_argument('--radius',type=int,default=16);a.add_argument('--k',type=int,default=239);a.add_argument('--iters',type=int,default=100);arg=a.parse_args();g,d=[pickle.load(open(q,'rb')) for q in [arg.data,arg.datum]]
    p=raw(g,np.array(arg.shapes).reshape(2,3))
    for j in [0,1]:
        c=Directions(g,d,p,j,arg.radius,arg.k);z=Program(c,arg.weights[2*j:2*j+2]).run(arg.iters);print('finished',j,c.cost(z),c.constraints(z).min(),flush=True);c.assign(z,p,j);pickle.dump(p,open(arg.out,'wb'))
