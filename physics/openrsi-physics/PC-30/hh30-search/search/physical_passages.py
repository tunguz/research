"""Carry a verified saddle chain to nearby energy, then fit both passages using the actual flow."""
import argparse
import json
import pickle
import warnings
from pathlib import Path
import numpy as np
from scipy.optimize import OptimizeWarning
from audit import read_cert
from allocate_ends import Motion
from local_faces_lp import Faces
from meshjoin import save,build,overlaps,breaks,grid
from build_budget import segments
from qmap import QMap,coordinates
from chart import chart
from plane_lp import window_lp

def parts(pre):
    pp=2
    out=[]
    for l,r in pre[2]:
        out.append(pre[0][pp:pp+r-l+1])
        pp+=r-l+1
    return out

def transplant(old,new,arc,cert,j,ia,ib):
    doc,zs,es=cert
    incoming=[(i,k) for i,k in es if k>i+30]
    last=[(i,k) for i,k in es if i>k+30]
    original_pre=pickle.load(open('trials/ready0529-pre.pkl','rb'))
    ng=sum(r-l+1 for l,r in original_pre[2])-13-16-11-15
    entry,fr=(ng-1,ng) if j==0 else incoming[0]
    to,exit_=last[j]
    inds=[entry]+list(range(fr,to+1))+[exit_]
    ee=[(inds.index(i),inds.index(k)) for i,k in es if i in inds and k in inds]
    F=chart(old['fixed'][j]);G=chart(new['fixed'][j])
    src=[F.local(zs[i]) for i in inds]
    bef,aft=arc[1-j][-ib-1],arc[j][ia]
    end1,end2=G.local(bef),G.local(aft)
    scale=np.array([end2[0,0]/src[-1][0,0],end1[0,1]/src[0][0,1]])
    vals=[bef]+[G.physical(q*scale) for q in src[1:-1]]+[aft]
    return dict(ia=ia,ib=ib,zs=vals,edges=ee,segments=doc['hsets'][to]['segments'])

def seed_model(g,pre,j,ia,ib):
    arcs=parts(pre)
    bef,aft=arcs[1-j][-ib-1],arcs[j][ia];f=g['fixed'][j];F=chart(f)
    G,A=F.local(bef),F.local(aft)
    k=[101,98][j]-(pre[2][1-j][1]-ib-len(g['refs'][1-j])//2+len(g['refs'][j])//2-pre[2][j][0]-ia)
    if k<2:return
    lam=float(coordinates(f['J']@f['u'],f['u'],f['s'])[0])
    sg=np.sign([A[0,0],G[0,1]])
    for wt in (4.,1.,.2,12.,.02,70):
        v=window_lp(G*sg,A*sg,lam,k,j==0,k//2,k//2+.5,0,True,(.5,.5),16,tolerance=1e-11,end_weight=wt)
        if not v:continue
        boxes,ed,sl=v;loc={0:bef,k:aft,**{i:F.physical(q*sg) for i,q in boxes.items()}}
        ts=sorted(loc)
        return dict(ia=ia,ib=ib,zs=[loc[t] for t in ts],edges=[(ts.index(i),ts.index(l)) for i,l in ed],segments=16)

def write_candidate(g,pre,arms,out,workers,reference=None):
    z,es=build(g,parts(pre),arms)
    ov=overlaps(z)
    print('complete chain',len(z),'overlap',ov[:4],flush=True)
    if len(z)>200 or ov:return
    save(out+'-raw',g,z,es,np.ones(len(z)),np.ones(len(z)),96,24,2,'3/11')
    p=Path(out+'-raw','certificate.json');d=json.loads(p.read_text())
    for i,j in es:
        if i>j+30:d['hsets'][i]['segments']=arms[int(j!=0)]['segments']
    p.write_text(json.dumps(d,indent=1)+'\n')
    if reference:
        from quickmesh import test
        return test(out+'-raw',out,reference)
    return segments(out+'-raw',out,workers)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ['geo','datum','pre','out']:p.add_argument(k)
    p.add_argument('--shift',type=float,nargs=4);p.add_argument('--saved');p.add_argument('--extra',type=int,default=3);p.add_argument('--workers',type=int,default=1)
    a=p.parse_args();warnings.filterwarnings('ignore',category=OptimizeWarning)
    g,d,pre=[pickle.load(open(f,'rb')) for f in [a.geo,a.datum,a.pre]]
    old=pickle.load(open('trials/c0529-ch.pkl','rb'));cert=read_cert('trials/ready0529')
    if a.shift:pre=Motion(g,d,pre).apply(np.asarray(a.shift).reshape(2,2))
    cro=parts(pre);arms=[]
    if Path(a.out+'-pass0.pkl').exists():
        pre,arms=pickle.load(open(a.out+'-pass0.pkl','rb'))
    for j in range(len(arms),2):
        candidates=[]
        if j==0 and a.saved:candidates.append(pickle.load(open(a.saved,'rb')))
        ic,bc=(13,16) if j==0 else (11,15)
        candidates.append(transplant(old,g,cro,cert,j,ic,bc))
        if j:
            for ia,ib in [(17,10),(17,11),(16,12),(14,14),(13,14),(15,13),(13,15),(10,16)]:
                r=seed_model(g,pre,j,ia,ib)
                if r:candidates.append(r)
        best=None
        for r in candidates:
            F=Faces(g,pre,r,a.extra,j)
            options=[(240,(1,1)),(180,(1,1)),(80,(1,1)),(130,(2,1))] if j==0 else [(24,None)]
            for seg,div in options:
                val,z=F.run(seg,div,3);print('physical fit',j,(r['ia'],r['ib']),seg,div,val,flush=True)
                if val is None or val<2e-9 or overlaps(z):continue
                pt,arm=F.export(z,seg)
                new=arm['zs']
                ints=breaks(F.P,new[-2],new[-1],'T')+breaks(F.P,new[-2],new[-1],'B')
                gap,se=grid(ints)
                if ints and gap<=0:continue
                arm['segments']=max(se,16)
                best=(pt,arm);break
            if best:break
        if best is None:raise SystemExit
        pre,arm=best;arms.append(arm)
        pickle.dump((pre,arms),open(a.out+'-pass'+str(j)+'.pkl','wb'))
    write_candidate(g,pre,arms,a.out,a.workers)
