"""Refit actual physical saddle faces with one grid vertex strictly between the two crossings."""
import argparse,pickle,warnings,json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
from qmap import QMap,mp,coordinates,fl
from diagonal_data import Inverse
from allocate_ends import Motion
from meshjoin import fit,overlaps,save
from build_budget import segments

class Faces:
    def __init__(self,g,pre,r,extra=2,saddle=0):
        i0,i1=pre[2][0];i2,i3=pre[2][1];n0=i1-i0+1
        v=2+n0+(i3-i2)-r['ib'];u=2+r['ia']
        if saddle==1:v,u=2+n0-1-r['ib'],2+n0+r['ia']
        self.n0,self.n1=v,u;self.pre=pre;self.extra=extra
        self.z=pre[0][v-extra:v]+r['zs']+pre[0][u+1:u+extra+1]
        es=r['edges'];self.junc=len(self.z)-extra-2
        self.es=[(i,i+1) for i in range(extra)]+[(i+extra,j+extra) for i,j in es]+[(i,i+1) for i in range(self.junc+1,len(self.z)-1)]
        self.P=QMap(g['E']);self.inv=Inverse(self.P);self.r=r
        self.N=len(self.z)
    def point(self,i,xy,back,t,sg):
        z=self.z[i];axis=1 if back else 0
        x=[0.,0.];x[axis]=sg;x[1-axis]=t
        A=np.zeros((2,4))
        for j in [0,1]:
            A[j,2*j]=.5*(1-x[j]);A[j,2*j+1]=.5*(1+x[j])
        x=np.asarray(x)+A@xy[i]
        return z['c']+x[0]*z['u']+x[1]*z['s'],A
    def matrices(self,xy,seg,grid,hold):
        N=self.N;rows=[];rhs=[];rate=[];base=[-1.,1.,-1.,1.]
        def add(i,j,b,t,sg,coord,sense,tar,bound,wt):
            v,A=self.point(i,xy,b,t,sg);p,J=(self.inv if b==1 else self.P)(v,True) if b!=2 else self.P(v,True)
            # b=2 denotes a forward image of an entry edge.
            zi,zj=self.z[i],self.z[j]
            raw=coordinates(p-zj['c'],zj['u'],zj['s'])
            U=fl([coordinates(J@v,zj['u'],zj['s']) for v in [zi['u'],zi['s']]]).T
            row=np.zeros((N,4));row[i]=sense*(U[coord]@A);row[j,tar]-=sense
            gap=sense*float(raw[coord]-base[tar]-xy[j,tar])
            rows.append(-row.ravel());rhs.append(gap-bound);rate.append(wt)
        for i,j in self.es:
            global_edge=i<self.extra or j>self.junc+1
            for back in [0,1]:
                a,h=(j,i) if back else (i,j);z=self.z[a];q=self.z[h]
                fn=self.inv if back else self.P;ax=back
                v,A=self.point(a,xy,back,0.,1);w,B=self.point(a,xy,back,0.,-1)
                ori=np.sign(float(coordinates(fn(v)-fn(w),q['u'],q['s'])[ax]))
                for sg in [-1.,1.]:
                    sign=sg*ori;tar=2*ax+int(sign>0)
                    for t in [-1.,0.,1.]:
                        add(a,h,back,t,sg,ax,sign,tar,(3.e-13 if global_edge else 2.0e-9),.06 if global_edge else 1.)
                    if not back and global_edge:
                        # On the two global ends, the marked corner also clears the physical entry face.
                        v,A=self.point(a,xy,0,sg,sg);w=fn(v);ab=fl(coordinates(w-q['c'],q['u'],q['s']))
                        if max(abs(ab-sg))<.003:
                            add(a,h,0,sg,sg,1,-sg,2+int(sg>0),1.2e-13,.035)
        # At the selected subdivision boundary the image is on the admissible side in both coordinates.
        for edge,sg in enumerate([-1.,1.] if grid is not None else []):
            i=self.junc;j=i+1;z=self.z[i];q=self.z[j]
            side_t=1. if sg==-1. else -1.
            t=side_t*(1.-2.*grid[edge]/(seg*1024))
            v,A=self.point(i,xy,2,t,sg);ab=fl(coordinates(self.P(v)-q['c'],q['u'],q['s']))
            for ax,direction in [(0,1.),(1,-1.)]:
                sign=np.sign(ab[ax]);tar=2*ax+int(sign>0)
                add(i,j,2,t,sg,ax,direction*sign,tar,5e-10,1.5)
        # A separating projection of each close pair remains available as widths change.
        for i in range(N):
            pi=self.z[i];Ui=fl([pi['u'],pi['s']])
            for j in range(i):
                pj=self.z[j];Uj=fl([pj['u'],pj['s']]);vec=np.r_[Ui,Uj][:,::-1]*[-1,1];off=vec@fl(pi['c']-pj['c'])
                den=np.sum(abs(vec@np.r_[Ui,Uj].T),axis=1);idx=np.argmax(abs(off)/den)
                if abs(off[idx])/den[idx]>1.28:continue
                v=vec[idx]*np.sign(off[idx])/den[idx];d=abs(off[idx])/den[idx]
                row=np.zeros((N,4));sep=d
                for k,U,s in [(i,Ui,1),(j,Uj,-1)]:
                    for ax,w in enumerate(s*(U@v)):
                        b=2*ax+int(w<0);row[k,b]=w;sep+=w*(base[b]+xy[k,b])
                rows.append(-row.ravel());rhs.append(sep-2e-7);rate.append(.3)
        A=np.column_stack([rows,rate])
        return A,np.asarray(rhs)
    def run(self,seg,grid,its=4):
        N=self.N;xy=np.zeros((N,4))
        for it in range(its):
            A,b=self.matrices(xy,seg,grid,False)
            lim=[(max(-.008,-.018-q),min(.008,.018-q)) for q in xy.ravel()]+[(-.01,3.e-5)]
            lim[:4]=[(0,0)]*4;lim[-5:-1]=[(0,0)]*4
            c=np.r_[np.zeros(4*N),-1.]
            s=linprog(c,A_ub=A,b_ub=b,bounds=lim,method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
            if not s.success:return None,None
            gain=s.x[-1]
            # Minimize movement at virtually the same clearance.
            n=4*N;M=np.block([[A[:,:-1],np.zeros((len(b),n))],[np.eye(n),-np.eye(n)],[-np.eye(n),-np.eye(n)]])
            s2=linprog(np.r_[np.zeros(n),np.ones(n)],A_ub=M,b_ub=np.r_[b-A[:,-1]*(gain-max(3e-10,.006*abs(gain))),np.zeros(2*n)],bounds=lim[:-1]+[(0,.02)]*n,method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-10})
            xy+=(s2.x[:n] if s2.success else s.x[:n]).reshape(N,4)
            if gain<-1e-6:break
        zout=[]
        for (xl,xh,yl,yh),z in zip(xy,self.z):
            zout.append(dict(c=z['c']+(xl+xh)*.5*z['u']+(yl+yh)*.5*z['s'],u=z['u']*(1+(xh-xl)*.5),s=z['s']*(1+(yh-yl)*.5)))
        return gain,zout
    def export(self,zs,seg):
        pre=self.pre;n=pre[0].copy();rr=dict(self.r)
        ei=self.extra;start=self.n0;end=self.n1
        n[start-ei:start+1]=zs[:ei+1];n[end:end+ei+1]=zs[-(ei+1):]
        rr['zs']=zs[ei:-ei] if ei else zs;rr['segments']=seg
        return (n,*pre[1:]),rr
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ['geo','datum','pre','saved','out']:p.add_argument(k)
    p.add_argument('--shift',nargs=4,type=float);p.add_argument('--extra',type=int,default=2);a=p.parse_args();warnings.filterwarnings('ignore',category=OptimizeWarning);g,d,pre,r=[pickle.load(open(f,'rb')) for f in [a.geo,a.datum,a.pre,a.saved]]
    if a.shift:pre=Motion(g,d,pre).apply(np.asarray(a.shift).reshape(2,2))
    F=Faces(g,pre,r,a.extra)
    for seg,grid in [(240,(1,1)),(200,(1,1)),(150,(1,1)),(245,(2,2)),(145,(2,2)),(160,(2,1)),(210,(3,2)),(100,(1,1)),(75,(1,1))]:
        val,z=F.run(seg,grid);print('local fixed-face LP',seg,grid,'clearance',val,flush=True)
        if val is None or val<3e-9 or overlaps(z):continue
        pt,arm=F.export(z,seg)
        r=fit(g,pt,[[],[(11,15),(15,14),(17,13),(13,15),(11,13),(13,13),(16,12),(17,10)]],[5,1,20],2,preferred={0:arm})
        if not r:continue
        zz,es,arms=r;out=a.out;save(out+'-raw',g,zz,es,np.ones(len(zz)),np.ones(len(zz)),96,24,2,'3/11');f=Path(out+'-raw/certificate.json');doc=json.loads(f.read_text())
        for s,t in es:
            if s>t+40:doc['hsets'][s]['segments']=arms[int(t!=0)]['segments']
        f.write_text(json.dumps(doc,indent=1)+'\n')
        if segments(out+'-raw',out,1):break
