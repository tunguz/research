"""Redistribute the available corner clearance using the checker's endpoint enclosures."""
import argparse
import json
import pickle
from fractions import Fraction as Fr
from multiprocessing import Pool
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from audit import read_cert
from boxes import number
from qmap import QMap, coordinates, fl, mp
from resolution import check

def ranges(job):
    i,j,sg,k=job
    c=check._G;eng=c['eng'];Q=eng.Q;one=eng.ONE
    h=c['hsets'][i];tf=check._target_forms(c['hsets'][j],Q)
    d=Fr(1,k*1024) if k else Fr(0);mid=sg*(1-d)
    sides=('L','T') if sg==1 else ('R','B')
    loss=[]
    for side in sides:
        p=check._edge_point(h,side,mid-d)
        q=check._edge_point(h,side,mid+d)
        tm=[([check.fx_floor((a+b)/2,Q),check.fx_floor((b-a)/2,Q)]+[0]*(eng.d-1),2) for a,b in zip(p,q)]
        Y,PY=eng.poincare(*tm,check.fx_floor(c['step'],Q),40)
        a,b=check._coords(eng,Y,PY,tf)
        if side in ('L','R'):
            lo,hi=eng.tm_range(a);v=lo-one if sg==1 else -hi-one
        else:
            lo,hi=eng.tm_range(b);v=one-hi if sg==1 else one+lo
        loss.append(v/one)
    return i,j,sg,loss

def identify(nodes,edges,P):
    chains=[];row=[]
    for i,j in sorted(edges):
        if j!=i+1:continue
        p,q=nodes[i],nodes[j]
        ok=True
        for sg in [1,-1]:
            image=P(p['c']+sg*(p['u']+p['s']))
            delta=image-q['c']-sg*(q['u']+q['s'])
            m=fl(coordinates(delta,q['u'],q['s']))
            if np.max(abs(m))>.003:ok=False
        if not ok:continue
        if not row or row[-1]!=i:
            row=[i];chains.append(row)
        row.append(j)
    return [r for r in chains if len(r)>4]

def optimize(nodes,chain,values,floors,P,sg,elastic,cap,retain):
    # Two coordinates specify each perturbed corner in the physical section plane.
    # Both ends stay fixed.  All covectors are evaluated before solving in binary64.
    N=len(chain);dim=2*N+1;A=[];b=[];terms=[]
    for l,(i,j) in enumerate(zip(chain,chain[1:])):
        a=nodes[i];q=nodes[j];p,J=P(a['c']+sg*(a['u']+a['s']),True)
        delta=p-q['c']-sg*(q['u']+q['s']);orient=np.array([sg,-sg])
        m=fl(coordinates(delta,q['u'],q['s']))*orient
        floor=np.maximum(m-np.array(floors[i,j,sg]),1.e-28)
        losses=np.maximum(m-np.array(values[i,j,sg])-floor,1.e-27)
        forms=np.linalg.inv(fl(np.array([q['u'],q['s']]).T))*orient[:,None]
        terms.append((m,losses,floor,forms,fl(J)))
    # Scale each displacement against its two neighbors' margins to condition the LP.
    sizes=np.zeros(N)
    for l,(m,loss,floor,forms,J) in enumerate(terms):
        desired=np.maximum(loss,np.maximum(m,0)*.05)
        dv=np.linalg.norm(np.linalg.solve(forms,np.diag(desired)),ord=1)
        sizes[l:l+2]=np.maximum(sizes[l:l+2],dv*4)
    for l,(m,loss,floor,forms,J) in enumerate(terms):
        for z in range(2):
            row=np.zeros(dim)
            row[2*l:2*l+2]=-forms[z]@J*sizes[l];row[2*l+2:2*l+4]=forms[z]*sizes[l+1];row[-1]=loss[z]
            norm=max(abs(row).max(),abs(m[z]),1e-90)
            A.append(row/norm);b.append((m[z]-1.12*floor[z])/norm)
            row=row.copy();row[-1]=0.
            A.append(row/norm);b.append((m[z]-retain*m[z])/norm)
    obj=np.zeros(dim);obj[-1]=-1
    # A bounded normalized displacement keeps all perturbations within the local linearization.
    bounds=[(-elastic,elastic)]*(2*N)+[(0,cap)]
    bounds[:2]=[(0,0)]*2;bounds[-3:-1]=[(0,0)]*2
    sol=linprog(obj,A_ub=A,b_ub=b,bounds=bounds,method='highs',options={'threads':1})
    if not sol.success:
        print('LP',chain[0],sg,sol.message,flush=True);return {}
    k=sol.x[-1]
    # Minimize the sum of normalized movements to localize any change.
    de=2*N
    fixed_b=np.array(b)-np.array(A)[:,-1]*max(k*.985,k-.003)
    coeff=np.asarray(A)[:,:-1]
    aa=np.block([[np.eye(de),-np.eye(de)],[-np.eye(de),-np.eye(de)]])
    aug=np.vstack((np.hstack((coeff,np.zeros_like(coeff))),aa))
    s2=linprog(np.r_[np.zeros(de),np.ones(de)],A_ub=aug,b_ub=np.r_[fixed_b,np.zeros(2*de)],
               bounds=bounds[:-1]+[(0,elastic)]*de,method='highs',options={'threads':1})
    disp=(s2.x[:de] if s2.success else sol.x[:-1]).reshape(N,2)*sizes[:,None]
    print('chain',chain[0],chain[-1],'sign',sg,'clearance factor',k,'max move',np.max(abs(disp)),flush=True)
    return {i:d for i,d in zip(chain,disp)}

def polish(src,out,settings,k,workers,elastic,cap,cachefile,retain,middle):
    d,z,edges=read_cert(src)
    c=check.load(src);P=QMap(mp.mpf(c['E'].numerator)/c['E'].denominator)
    c.update(deg=settings['tm_degree'],order=settings['order'],bits=settings['bits'],step=Fr(settings['step']))
    chains=identify(z,edges,P)
    if cachefile and Path(cachefile).is_file():vals=pickle.load(open(cachefile,'rb'))
    else:
        jobs=[(i,j,sg,k) for ch in chains for i,j in zip(ch,ch[1:]) for sg in [1,-1]]
        with Pool(workers,initializer=check._init_worker,initargs=(c,)) as pool:
            vals={(i,j,sg):v for i,j,sg,v in pool.imap_unordered(ranges,jobs,chunksize=1)}
        if cachefile:pickle.dump(vals,open(cachefile,'wb'))
    if middle:
        trimmed=[]
        for ch in chains:
            ix=np.argmax([np.linalg.norm(fl(z[i]['u']+z[i]['s'])) for i in ch])
            trimmed.append(ch[max(0,ix-middle):min(len(ch),ix+middle+1)])
        chains=trimmed
    floorfile=cachefile+'.floor' if cachefile else ''
    if floorfile and Path(floorfile).is_file():floors=pickle.load(open(floorfile,'rb'))
    else:
        jobs=[(i,j,sg,0) for ch in chains for i,j in zip(ch,ch[1:]) for sg in [1,-1]]
        with Pool(workers,initializer=check._init_worker,initargs=(c,)) as pool:
            floors={(i,j,sg):v for i,j,sg,v in pool.imap_unordered(ranges,jobs,chunksize=1)}
        if floorfile:pickle.dump(floors,open(floorfile,'wb'))
    for ch in chains:
        shift=[optimize(z,ch,vals,floors,P,sg,elastic,cap,retain) for sg in [1,-1]]
        for i in ch:
            a=z[i];dp,dm=[s.get(i,np.zeros(2)) for s in shift]
            ec=(dp+dm)/2;ed=(dp-dm)/2
            du,ds=coordinates(ed,a['u'],a['s'])
            a['c']=a['c']+ec;a['u']=a['u']*(1+du);a['s']=a['s']*(1+ds)
            h=d['hsets'][i];h.update(center=[number(v) for v in a['c']],u=[number(v) for v in a['u']],s=[number(v) for v in a['s']])
    d['integrator']=settings
    out=Path(out);out.mkdir(exist_ok=True,parents=True);(out/'certificate.json').write_text(json.dumps(d,indent=1)+'\n')

if __name__=='__main__':
    import warnings
    from scipy.optimize import OptimizeWarning
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('out');p.add_argument('--k',type=int,default=80);p.add_argument('--workers',type=int,default=2);p.add_argument('--bits',type=int,default=126);p.add_argument('--order',type=int,default=20);p.add_argument('--step',default='2/9');p.add_argument('--elastic',type=float,default=120.);p.add_argument('--cap',type=float,default=12.);p.add_argument('--cache');p.add_argument('--retain',type=float,default=.75);p.add_argument('--middle',type=int,default=27)
    a=p.parse_args();polish(a.src,a.out,dict(bits=a.bits,order=a.order,tm_degree=2,step=a.step),a.k,a.workers,a.elastic,a.cap,a.cache,a.retain,a.middle)
