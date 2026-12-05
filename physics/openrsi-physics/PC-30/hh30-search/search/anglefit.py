"""Estimate the action consumed by the endpoint range bound for alternative window orientations."""
import argparse
import pickle
import numpy as np
from pathlib import Path
from qmap import fl
from diagonal import *
from pivot import fit_pivot,pivot_bounds,vectors

def hess(P,z):
    h=2e-6
    return np.array([(P(z+h*v,True)[1]-P(z-h*v,True)[1])/(2*h) for v in np.eye(2)]).transpose(1,2,0)

class WidthCost:
    def __init__(self,data,base,amp):
        self.data=data;self.extra=[];self.arcs=[];self.amp=amp
        self.cuts=choose(data,base)[0]
        D=Map(float(data['E']));self.lam=float(coordinates(data['fixed'][0]['J']@data['fixed'][0]['u'],data['fixed'][0]['u'],data['fixed'][0]['s'])[0])
        self.layout=[]
        for j,(l,r) in enumerate(self.cuts):
            arc=data['arcs'][j][l:r+1];self.arcs.append(arc)
            p=fl([[z['plus'],z['minus']] for z in arc])
            H=np.array([[hess(D,pt) for pt in row] for row in p[:-1]])
            tang=np.empty_like(p);tang[1:-1]=(p[2:]-p[:-2])/2;tang[0]=p[1]-p[0];tang[-1]=p[-1]-p[-2]
            self.layout.append((fl([a['d'] for a in arc]),fl([a['n'] for a in arc]),H,tang[1:]))
    def run(self,j,params,k=180,ab=None,extra=None):
        arc=self.arcs[j]
        if ab is None:
            ab,err=pivot_bounds(arc,params,.004,extra)
            if err:return None
        A,B=ab;d,n,H,tangent=self.layout[j]
        width=(A+B)[:,None]
        u=(B[:,None]*d+n)/width
        s=(A[:,None]*d-n)/width
        forms=np.linalg.inv(np.stack((u[1:],s[1:]),axis=2))
        def second(v,axis):
            return np.einsum('ia,isabc,ib,ic->is',forms[:,axis],H,v[:-1],v[:-1])
        sign=np.array([1.,-1.])
        ca=second(s,0)*sign
        cb=-second(u,1)*sign
        # The even coefficient of a monotone Taylor model can be lost at an endpoint.
        # The cubic remainder is estimated with a positive width-dependent penalty.
        ca=np.maximum(ca,0.)+.008*abs(ca)
        cb=np.maximum(cb,0.)+.008*abs(cb)
        va=u[1:,None,:]*ca[:,:,None]-s[1:,None,:]*cb[:,:,None]
        area=abs(tangent[:,:,0]*va[:,:,1]-tangent[:,:,1]*va[:,:,0])
        perstep=area/(2*(1024*k)**2*np.log(self.lam)*self.amp)
        return perstep.sum(axis=0),perstep,ab
if __name__=='__main__':
    import sys
    from scatter import geom
    ap=argparse.ArgumentParser();ap.add_argument('data');ap.add_argument('datum');ap.add_argument('--base',type=float,default=2e-8);ap.add_argument('--k',type=int,default=185);ap.add_argument('--weight',type=float,nargs=4,default=[1.]*4);ap.add_argument('--samples',type=int,default=260);ap.add_argument('--top',type=int,default=12)
    a=ap.parse_args();data=pickle.load(open(a.data,'rb'));M=geom(pickle.load(open(a.datum,'rb')))
    engine=WidthCost(data,a.base,np.mean(abs(M[2])))
    rng=np.random.default_rng(1703)
    pars=[(1.,1.,0)]+[(sa,sb,sh) for sa in [.24,.55,1.15,2.4,7.] for sb in [.24,.55,1.15,2.4,7.] for sh in [-5,0,5]]
    for i in range(a.samples):
        pars.append((*np.exp(rng.uniform(-2.4,3.5,2)),int(rng.integers(-12,13))))
    for j in range(2):
        sol=[]
        for pp in pars:
            rr=engine.run(j,pp,a.k)
            if rr is None:continue
            cost=rr[0];sol.append(((cost/np.array(a.weight[2*j:2*j+2])).max(),*pp,*cost))
            if pp==pars[0]:print('default',j,cost,flush=True)
        for row in sorted(sol)[:a.top]:print('arc',j,'cost/params/sides',*row,flush=True)
