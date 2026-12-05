"""Resolve small saddle margins with accurately shot one-step face tests and flexible cuts."""
import argparse,itertools,pickle,warnings
from scipy.optimize import OptimizeWarning
import numpy as np
from passages import build,localcheck,local_coords,decode,passages,overlaps
from plane_lp import window_lp
from qmap import QMap,coordinates,fl
from hh import Map
from diagonal import endpoints as actual
from boxes import save

def fit(d,pre,n,branch,tol,limit,modes,keep):
    arr=[]
    v=2
    for l,r in pre[2]:
        arr.append(pre[0][v:v+r-l+1]);v+=r-l+1
    opts=passages(d,arr,36,2,27,tol)
    mid=[len(z)//2 for z in d['refs']]
    D=Map(float(d['E']));arms=[];P=QMap(d['E'])
    for j,S in enumerate(opts):
        h=1-j;f=d['fixed'][j];opt=j==branch
        lam=float(coordinates(f['J']@f['u'],f['u'],f['s'])[0])
        before=arr[h][::-1];after=arr[j];cs=[]
        for _,mar,o,ia,ib,k in S:
            flight=pre[2][h][1]-ib-mid[h]+k+mid[j]-pre[2][j][0]-ia
            if flight==n[j] and o==opt and k>=2+int(o):cs.append((mar,ia,ib,k))
        # Many neighboring cuts have comparable full-flight margins. Try the widest first.
        cs.sort(reverse=True)
        print('saddle',j,'candidates',len(cs),'top macro',cs[:5],flush=True)
        best=None;tried=0;bestbad=-np.inf;found=[];largest=0
        for pr,ia,ib,k in cs:
            G0=local_coords(f,before[ib]);F0=local_coords(f,after[ia]);sg=np.sign([F0[0,0],G0[0,1]])
            G=G0*sg;F=F0*sg
            if min(G[0,0],F[0,1])<0:continue
            for m in (sorted(range(1,k-1),key=lambda t:abs(k/2-t)) if opt else [k//2]):
                for mode,ab in modes:
                    if not opt and ab!=(.5,.5):continue
                    tried+=1
                    r=window_lp(G,F,lam,k,opt,m,m+.5,mode,True,ab,10,tolerance=tol)
                    if not r:continue
                    boxes,ed,sl=r;largest=max(largest,sl)
                    loc={0:before[ib],k:after[ia]}
                    loc.update({t:decode(f,*sg,x) for t,x in boxes.items()})
                    times=sorted(loc);zs=[loc[t] for t in times];es=[(times.index(a),times.index(b)) for a,b in ed]
                    if overlaps(before[ib+1:ib+6]+zs+after[ia+1:ia+6]):continue
                    mar=localcheck(D,zs,es)[0][0]
                    if mar>bestbad:
                        bestbad=mar
                        if mar>0 or tried%40==0:print('local',j,'mar',mar,'cuts',ia,ib,k,'m',m,'slack',sl,'tests',tried,flush=True)
                    if mar< -2e-8:continue
                    am=actual({'E':d['E'],'fixed':[]},zs,es,5,True)[0][0]
                    if am<2e-9:continue
                    candidate=dict(ia=ia,ib=ib,score=ia+ib-k,k=k,m=m,opt=opt,mar=am,zs=zs,edges=es)
                    found.append(candidate)
                    if best is None or am>best['mar']:best=candidate
                    if len(found)>=keep:break
                if len(found)>=keep or tried>=limit:break
            if len(found)>=keep or tried>=limit:break
        print('saddle',j,'completed',tried,'largest linear slack',largest,'best gap',bestbad,'number passed',len(found),flush=True)
        if best is None:return
        arms.append(best)
    z,es=build(d,arr,arms);v=overlaps(z)
    print('assembled',len(z),len(es),'overlaps',v,flush=True)
    if not v:return z,es
if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    p=argparse.ArgumentParser();p.add_argument('datum');p.add_argument('pre');p.add_argument('out');p.add_argument('--tol',type=float,default=4e-9);p.add_argument('--limit',type=int,default=1000);p.add_argument('--keep',type=int,default=2);p.add_argument('--n',nargs=2,type=int,default=[101,98]);p.add_argument('--branch',type=int,default=0);p.add_argument('--bits',type=int,default=96)
    a=p.parse_args();d,r=[pickle.load(open(f,'rb')) for f in [a.datum,a.pre]]
    modes=[(0,(.5,.5)),(0,(0.,0.)),(0,(1.,1.)),(2,(.5,.5)),(3,(.5,.5)),(0,(.8,.2)),(0,(.2,.8))]
    v=fit(d,r,a.n,a.branch,a.tol,a.limit,modes,a.keep)
    if v:save(a.out,d,*v,np.ones(len(v[0])),np.ones(len(v[0])),a.bits,24,2,'3/11')
