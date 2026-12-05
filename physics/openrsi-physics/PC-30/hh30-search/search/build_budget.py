"""Assemble strict global arcs, fit both saddle passages, and tune each source's subdivision."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from multiprocessing import Pool
from pathlib import Path
import pickle
import warnings
import numpy as np
from scipy.optimize import OptimizeWarning
from boxes import save
from fast_bounds import init
from resolution import endpoint,check
from polish import ranges
from strictcost import strict,hparams
from meshjoin import fit
from qmap import QMap,fl,cross,coordinates
from chart import chart
from scatter import geom,endpoints
from transport_cost import Prices,solve
from diagonal import vectors

def transfer(data,old,pre):
    R=QMap(data['E']);assert len(data['arcs'])==len(old['arcs'])==2
    start=2
    for j,(l,r) in enumerate(pre[2]):
        assert len(data['arcs'][j])==len(old['arcs'][j])
        A,B=pre[3][j]
        for k,z in enumerate(data['arcs'][j][l:r+1]):
            u,s=vectors(z,A[k],B[k]);pre[0][start+k]={'c':z['c'],'u':u,'s':s}
        start+=r-l+1
    return pre

def sample(data,datum,pre,settings,workers,cache):
    nodes,_,cuts,_=pre
    n=2;tasks=[]
    for l,r in cuts:
        tasks.extend((i,i+1,sg,256) for i in range(n,n+r-l) for sg in (1,-1));n+=r-l+1
    env=dict(E=Fraction(data['E']),bits=settings[0],order=settings[1],deg=2,step=Fraction(settings[2]),hsets=[hparams(z,i) for i,z in enumerate(nodes)])
    if Path(cache).exists():vals=pickle.load(open(cache,'rb'))
    else:
        if workers==1:
            init(env);vals={(i,j,sg):q for i,j,sg,q in map(ranges,tasks)}
        else:
            with Pool(workers,initializer=init,initargs=(env,)) as pp:
                vals={(i,j,sg):q for i,j,sg,q in pp.imap_unordered(ranges,tasks)}
        pickle.dump(vals,open(cache,'wb'))
    p=0;tot=[];P=QMap(data['E']);n=2;amp=np.mean(abs(geom(datum)[2]))
    for j,(l,r) in enumerate(cuts):
        arc=data['arcs'][j][l:r+1];mid=len(data['arcs'][j])//2-l;gaps=[]
        for ss,sg in enumerate([1,-1]):
            key='plus' if sg==1 else 'minus';pts=[v[key] for v in arc];dot=0.
            # Use both local action differentials in their own saddle charts.
            gradient=[]
            for end in [0,1]:
                fi=(j+end)%2;f=data['fixed'][fi];ct=chart(f)
                xy=ct.inverse(fl(coordinates(pts[-1 if end else 0]-f['c'],f['u'],f['s'])))
                sn=np.sign(float(coordinates(data['refs'][fi][2]-f['c'],f['u'],f['s'])[0]*coordinates(data['refs'][1-fi][-3]-f['c'],f['u'],f['s'])[1]))
                gradient.append(sn*abs(float(cross(f['u'],f['s'])))*np.linalg.solve((ct.V@ct.jac(xy)).T,xy[::-1])/amp)
            for interval,reverse in [(range(mid),False),(reversed(range(mid,len(arc)-1)),True)]:
                row=gradient[int(reverse)]
                for k in interval:
                    i=n+k;q=nodes[i+1];f,J=P(pts[k],True)
                    true=fl(coordinates(f-pts[k+1],q['u'],q['s']))*[sg,-sg]
                    loss=np.maximum(true-vals[i,i+1,sg],1e-27)
                    a,b=loss+np.minimum(9*loss,2e-18)
                    M=np.linalg.inv(np.asarray([coordinates(J@v,q['u'],q['s']) for v in [nodes[i]['u'],nodes[i]['s']]],float).T)[1]*[-1,1]
                    if M@[a,b]<0:
                        if M[0]>0:a=max(a,-1.03*M[1]*b/M[0])
                        elif M[1]>0:b=max(b,-1.03*M[0]*a/M[1])
                    if not reverse:row=np.linalg.solve(fl(J).T,row)
                    dot+=row@fl(q['u']*a-q['s']*b)
                    if reverse:row=row@fl(J)
            gaps.append(dot)
        n+=r-l+1;tot.append(gaps)
    return np.asarray(tot)

def segments(src,out,workers):
    c=check.load(src);d=json.loads((Path(src)/'certificate.json').read_text());counts=[1]*len(d['hsets']);bad=[]
    jobs=[(i,j,s,sg) for i,j in c['edges'] for s,sg in [('L',1),('R',-1),('T',1),('B',-1)]]
    c['ks']=[1,4,10,22,45,77,110,145,176,202,225,241,249,253,256]
    with Pool(workers,initializer=init,initargs=(c,)) as pp:
        for i,j,s,sg,k in pp.imap_unordered(endpoint,jobs):
            if not k:bad.append((i,j,s,sg))
            counts[i]=max(counts[i],k or 256)
    for i,h in enumerate(d['hsets']):
        if h['segments']<=1:h['segments']=min(256,counts[i]+(1 if counts[i]>15 else 0))
        else:h['segments']=max(counts[i],h['segments'])
    out=Path(out);out.mkdir(exist_ok=True);(out/'certificate.json').write_text(json.dumps(d,indent=1)+'\n')
    print('corner preflight',Counter(counts),'unresolved',bad,flush=True)
    return not bad

if __name__=='__main__':
    p=ArgumentParser()
    for label in ['geometry','datum','initial','stem']:p.add_argument(label)
    p.add_argument('--previous');p.add_argument('--weights',type=float,nargs=4);p.add_argument('--workers',type=int,default=1);p.add_argument('--gain',type=float,default=1.003);p.add_argument('--alloc',type=float,default=.30);p.add_argument('--redist',type=float,default=.998);p.add_argument('--steps',type=int,default=45);p.add_argument('--r',type=int,default=19);p.add_argument('--no-opt',action='store_true');p.add_argument('--bits',type=int,default=96);p.add_argument('--order',type=int,default=24);p.add_argument('--step',default='3/11');p.add_argument('--skip-join',action='store_true');p.add_argument('--budget',type=float,nargs=4);p.add_argument('--reuse-loss');p.add_argument('--keep',type=int,default=3)
    a=p.parse_args();warnings.filterwarnings('ignore',category=OptimizeWarning)
    load=lambda path:pickle.load(open(path,'rb'))
    data,d,pre=[load(f) for f in [a.geometry,a.datum,a.initial]];S=a.stem
    if a.previous:pre=transfer(data,load(a.previous),pre)
    lam,K,A,ph,_=geom(d);lo,hi,*_=endpoints(lam,K,A,ph,np.array([101,98]),0);available=hi-lo
    if not a.no_opt:
        if Path(S+'-shape.pkl').exists():pre=load(S+'-shape.pkl')
        else:
            for j in [0,1]:
                C=Prices(data,d,pre,j,a.r,256);v=solve(C,np.array(a.weights).reshape(2,2)[j] if a.weights else available[j],a.steps,.003);C.assign(v,pre,j)
            pickle.dump(pre,open(S+'-shape.pkl','wb'))
    loss=a.reuse_loss or S+'-loss.pkl';settings=[a.bits,a.order,a.step]
    prices=sample(data,d,pre,settings,a.workers,loss)
    budget=prices*a.gain+np.maximum(0.,available-prices*a.gain)*a.alloc if a.budget is None else np.array(a.budget).reshape(2,2)
    print('measured cost',prices,'available',available,'budget',budget,'ratio',available/prices,flush=True)
    strict(data,d,pre,[101,98],0,256,1.,settings,1,loss,a.redist,budget)
    pickle.dump(pre,open(S+'-pre.pkl','wb'))
    if a.skip_join:raise SystemExit
    cs=[[(13,16),(12,15),(13,15),(12,16),(12,17),(14,16),(13,17),(12,18),(14,15),(15,17)],[(11,15),(11,13),(12,14),(11,14),(12,15),(10,14),(11,16)]]
    fitresult=fit(data,pre,cs,[4,12,24,2,1],a.keep)
    if fitresult:
        z,es,arms=fitresult;save(S+'-raw',data,z,es,np.ones(len(z)),np.ones(len(z)),a.bits,a.order,2,a.step)
        f=Path(S+'-raw/certificate.json');doc=json.loads(f.read_text())
        for s,t in es:
            if s>t+40:doc['hsets'][s]['segments']=arms[0 if t==0 else 1]['segments']
        f.write_text(json.dumps(doc,indent=1)+'\n')
        segments(S+'-raw',S,a.workers)
