"""Preflight the checker enclosures on the deepest subpiece abutting a diagonal corner."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import check
import argparse,json
from fractions import Fraction as Fr
from multiprocessing import Pool
from time import monotonic

def endpoint(job):
    i,j,side,sg=job
    c=check._G;eng=c['eng'];Q=eng.Q;ONE=eng.ONE;zeros=[0]*(eng.d-1);h=c['hsets'][i]
    tf=check._target_forms(c['hsets'][j],Q)
    ks=c['ks']
    for k in ks:
        half=Fr(1,k*1024)
        m=sg*(1-half)
        t0,t1=m-half,m+half
        q0=check._edge_point(h,side,t0);q1=check._edge_point(h,side,t1)
        tm=[]
        for v,w in zip(q0,q1):
            tm.append(([check.fx_floor((v+w)/2,Q),check.fx_floor((w-v)/2,Q)]+zeros,2))
        try:Y,PY=eng.poincare(*tm,check.fx_floor(c['step'],Q),40)
        except check.Fail:continue
        A,B=check._coords(eng,Y,PY,tf)
        al,ah=eng.tm_range(A);bl,bh=eng.tm_range(B)
        if al>ONE or ah<-ONE:break
        if side in ('T','B') and (bh<ONE or bl>ONE) and (bh<-ONE or bl>-ONE):break
    else:k=0
    return i,j,side,sg,k

def tune(src,out,settings,workers,klist,safety=1.15):
    c=check.load(src);doc=json.loads((Path(src)/'certificate.json').read_text())
    c.update(deg=settings['tm_degree'],order=settings['order'],bits=settings['bits'],step=Fr(settings['step']),ks=klist)
    t=monotonic()
    jobs=[(i,j,s,sg) for i,j in c['edges'] if i!=j for s,sg in [('L',1),('R',-1),('T',1),('B',-1)]]
    ks=[1]*len(doc['hsets']);bad=[]
    with Pool(workers,initializer=check._init_worker,initargs=(c,)) as p:
        for i,j,s,sg,k in p.imap_unordered(endpoint,jobs,chunksize=1):
            if k==0:bad.append((i,j,s,sg))
            ks[i]=max(ks[i],k or 256)
    from collections import Counter
    print('corner segments',Counter(ks),'unresolved',bad,'wall',monotonic()-t,flush=True)
    doc['integrator']=settings
    for n,k in zip(doc['hsets'],ks):
        n['segments']=min(256,max(1,int(k*safety+0.9999999)))
    Path(out).mkdir(exist_ok=True,parents=True)
    (Path(out)/'certificate.json').write_text(json.dumps(doc,indent=1)+'\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('src');ap.add_argument('out');ap.add_argument('--workers',type=int,default=4);ap.add_argument('--bits',type=int,default=120);ap.add_argument('--order',type=int,default=20);ap.add_argument('--degree',type=int,default=2);ap.add_argument('--step',default='1/4');ap.add_argument('--safety',type=float,default=1.1);ap.add_argument('--grid',type=int,nargs='+',default=[1,4,16,32,48,72,100,144,208,256])
    a=ap.parse_args();tune(a.src,a.out,dict(bits=a.bits,order=a.order,tm_degree=a.degree,step=a.step),a.workers,a.grid,a.safety)
