"""Allocate local face clearance to the junctions and fit their entry crossings to the available grid."""
import argparse,json,pickle,warnings
from pathlib import Path
import numpy as np
from scipy.optimize import OptimizeWarning,brentq
from finejoin import actual,build,localcheck,local_coords,decode,overlaps,save
from plane_lp import window_lp
from qmap import QMap,fl,coordinates
from hh import Map
def breaks(P,s,t,side,samples=11):
    sig=1 if side=='T' else -1
    def fun(x):
        p=P(s['c']+s['u']*float(x)+sig*s['s'])
        return fl(coordinates(p-t['c'],t['u'],t['s']))
    gr=np.linspace(-1,1,samples);vr=np.array([fun(x) for x in gr]);roots={}
    for axis in (0,1):
        for sign in (-1,1):
            vals=vr[:,axis]-sign
            for k in np.flatnonzero(vals[:-1]*vals[1:]<=0):
                x=brentq(lambda y:fun(y)[axis]-sign,gr[k],gr[k+1],xtol=1e-15)
                v=fun(x);j=1-axis
                if abs(abs(v[j])-1)<.07:
                    roots.setdefault(tuple(np.sign(v)),{}).setdefault(axis,[]).append(x)
    return [(min(x,y),max(x,y)) for r in roots.values() if 0 in r and 1 in r for x in r[0] for y in r[1] if abs(x-y)<.05]
def grid(intervals):
    if not intervals:return .01,16
    k=np.arange(1,257);delta=2./(1024*k)
    vv=np.zeros((len(intervals),len(k)))
    for i,(a,b) in enumerate(intervals):
        m=(a+b)/2;near=np.rint((m+1)/delta)*delta-1
        vv[i]=np.minimum(near-a,b-near)
    v=vv.min(axis=0);idx=np.argmax(v-.000000000003*k)
    return v[idx],int(k[idx])
def fit(d,pre,options,weights,keep,preferred=None):
    arcs=[];ii=2
    for l,r in pre[2]:arcs.append(pre[0][ii:ii+r-l+1]);ii+=r-l+1
    P=QMap(d['E']);D=Map(float(d['E']));arms=[]
    for j,choices in enumerate(options):
        if preferred is not None and j in preferred:
            arms.append(preferred[j]);continue
        h=1-j;f=d['fixed'][j];lam=float(coordinates(f['J']@f['u'],f['u'],f['s'])[0]);best=None;num=0
        for ia,ib in choices:
            k=[101,98][j]-(pre[2][h][1]-ib-len(d['refs'][h])//2+len(d['refs'][j])//2-pre[2][j][0]-ia)
            if k<3:continue
            before=arcs[h][-(ib+1)];after=arcs[j][ia];G=local_coords(f,before);F=local_coords(f,after);sg=np.sign([F[0,0],G[0,1]]);G*=sg;F*=sg
            for wt in weights:
                for m in ([k//2,k//2-1,k//2+1] if j==0 else [k//2]):
                    for mode,a in [(0,(.5,.5)),(0,(0.,0.)),(0,(1.,1.)),(2,(.5,.5)),(3,(.5,.5)),(0,(.2,.8)),(0,(.8,.2))]:
                        if j and a!=(.5,.5):continue
                        sol=window_lp(G,F,lam,k,j==0,m,m+.5,mode,True,a,13,tolerance=1e-9,end_weight=wt)
                        if not sol:continue
                        boxes,ed,sl=sol
                        z={0:before,k:after,**{t:decode(f,*sg,Q) for t,Q in boxes.items()}}
                        ts=sorted(z);zs=[z[t] for t in ts];es=[(ts.index(a),ts.index(b)) for a,b in ed]
                        if overlaps(arcs[h][-ib-5:-ib-1]+zs+arcs[j][ia+1:ia+5]):continue
                        mar=localcheck(D,zs,es)[0][0]
                        if mar< -1.e-8:continue
                        intervals=breaks(P,zs[-2],zs[-1],'B')+breaks(P,zs[-2],zs[-1],'T')
                        gap,seg=grid(intervals)
                        if gap<1e-10:continue
                        am=actual(dict(E=d['E'],fixed=[]),zs,es,3,True)[0][0]
                        if am<3e-9:continue
                        res=dict(ia=ia,ib=ib,k=k,m=m,opt=(j==0),mar=am,zs=zs,edges=es,intervals=intervals,gap=gap,segments=seg)
                        val=min(gap*2.5,am)
                        if best is None or val>best[0]:
                            best=val,res
                            print('saddle',j,'cuts',ia,ib,'weight',wt,'physical margin',am,'roots',intervals,'grid slack',gap,'at',seg,flush=True)
                        num+=1
                        if num>=keep:break
                    if num>=keep:break
                if num>=keep:break
            if num>=keep:break
        if best is None:print('no sampled junction passed',j,flush=True);return
        arms.append(best[1])
    z,es=build(d,arcs,arms);print('assembled',len(z),'overlap',overlaps(z),'segments',[r['segments'] for r in arms],flush=True)
    if not overlaps(z):return z,es,arms
if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    p=argparse.ArgumentParser();p.add_argument('data');p.add_argument('pre');p.add_argument('out');p.add_argument('--weights',nargs='+',type=float,default=[12,35,4,80,1]);p.add_argument('--keep',type=int,default=3);p.add_argument('--reuse');a=p.parse_args()
    d,pre=[pickle.load(open(f,'rb')) for f in [a.data,a.pre]]
    cs=[[(13,16),(12,15),(13,15),(12,16),(12,17),(14,16),(13,17),(12,18),(14,15)],[(11,15),(11,13),(12,14),(11,14),(12,15),(10,14)]]
    r=fit(d,pre,cs,a.weights,a.keep)
    if r:
        z,es,arms=r;save(a.out,d,z,es,np.ones(len(z)),np.ones(len(z)),96,24,2,'3/11')
        p=Path(a.out)/'certificate.json';doc=json.loads(p.read_text())
        if a.reuse:
            old=json.loads((Path(a.reuse)/'certificate.json').read_text())
            key=lambda n:tuple(tuple(n[k]) for k in ('center','u','s'))
            known={key(n):n['segments'] for n in old['hsets']}
            for n in doc['hsets']:n['segments']=known.get(key(n),18)
        for s,t in es:
            if s>t+40:doc['hsets'][s]['segments']=arms[0 if t==0 else 1]['segments']
        p.write_text(json.dumps(doc,indent=1)+'\n')
