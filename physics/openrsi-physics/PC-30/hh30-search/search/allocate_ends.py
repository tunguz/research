"""Redistribute the unused action of each strict arc between its two saddle passages."""
import argparse,copy,json,pickle,warnings
from pathlib import Path
import numpy as np
from scipy.optimize import OptimizeWarning
from build_budget import segments
from chart import chart
from diagonal import vectors
from qmap import QMap,coordinates,fl,cross
from meshjoin import fit
from scatter import geom,endpoints
from boxes import save

class Motion:
    def __init__(self,data,d,pre):
        self.pre=pre;self.data=data;self.parts=[]
        P=QMap(data['E']);lam,K,A,ph,_=geom(d)
        self.lo,self.hi,kick,_=endpoints(lam,K,A,ph,np.array([101,98]),0)
        ptr=2
        for j,(l,r) in enumerate(pre[2]):
            arc=data['arcs'][j][l:r+1];m=len(data['arcs'][j])//2-l
            samples=pre[0][ptr:ptr+len(arc)];dirs=np.zeros((2,len(arc),2),dtype=object)
            for ss,sg in enumerate([1,-1]):
                shift=(d['arcs'][j][ss,0,l+m]-d['arcs'][j][ss,1,l+m])/kick[j,ss]
                dirs[ss,m]=shift
                for k in range(m,len(arc)-1):
                    s=samples[k];q=s['c']+sg*(s['u']+s['s']);J=P(q,True)[1];dirs[ss,k+1]=J@dirs[ss,k]
                for k in range(m-1,-1,-1):
                    s=samples[k];q=s['c']+sg*(s['u']+s['s']);J=P(q,True)[1];dirs[ss,k]=coordinates(dirs[ss,k+1],*J.T)
            self.parts.append((j,ptr,arc,samples,dirs));ptr+=len(arc)
    def apply(self,delta):
        n=self.pre[0].copy();out=(n,*self.pre[1:])
        for j,ptr,arc,src,dirs in self.parts:
            A,B=self.pre[3][j]
            for k,z in enumerate(src):
                off=dirs[:,k,:]*delta[j,:,None];c=z['c']+off.sum(axis=0)*.5
                span=z['u']+z['s']+(off[0]-off[1])*.5
                u,s=vectors(dict(d=span,n=arc[k]['n']),A[k],B[k]);n[ptr+k]=dict(c=c,u=u,s=s)
        return out

def assemble(g,d,pre,dest,counts,weights,keep):
    options=[[(13,16),(12,15),(13,15),(12,16),(12,17),(14,16),(13,17),(12,18),(14,15),(15,17),(11,20),(15,15),(16,16)],[(11,15),(11,13),(12,14),(11,14),(12,15),(10,14),(11,16),(13,15)]]
    res=fit(g,pre,options,weights,keep)
    if res is None:return False
    z,es,arms=res;save(dest+'-raw',g,z,es,np.ones(len(z)),np.ones(len(z)),96,24,2,'3/11')
    f=Path(dest+'-raw/certificate.json');doc=json.loads(f.read_text())
    for s,t in es:
        if s>t+40:doc['hsets'][s]['segments']=arms[t!=0]['segments']
    f.write_text(json.dumps(doc,indent=1)+'\n');return segments(dest+'-raw',dest,counts)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ['geometry','datum','pre','out']:p.add_argument(k)
    p.add_argument('--balance',nargs=4,required=True,type=float)
    p.add_argument('--factor',nargs='+',type=float,default=[.80,.93,.68,.36,.15]);p.add_argument('--keep',type=int,default=2);p.add_argument('--workers',type=int,default=1)
    a=p.parse_args();warnings.filterwarnings('ignore',category=OptimizeWarning);g,d,pre=[pickle.load(open(f,'rb')) for f in [a.geometry,a.datum,a.pre]];M=Motion(g,d,pre)
    remaining=M.hi-M.lo-np.array(a.balance).reshape(2,2)
    for f in a.factor:
        delta=remaining*(.5-np.array([f,1-f])[:,None])*[1.,-1.];print('saddle zero share',f,'displacements',delta.ravel(),flush=True)
        trial=M.apply(delta)
        if assemble(g,d,trial,a.out,a.workers,[8,3,20,60,1],a.keep):break
