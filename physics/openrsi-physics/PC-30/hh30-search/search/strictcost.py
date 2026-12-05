"""Set strict corner displacements using the actual validated width loss on each face."""
import argparse,pickle,warnings
from fractions import Fraction as Fr
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import OptimizeWarning
from scatter import geom,endpoints
from chart import chart
from polish import ranges,check
from variant import raw
from passages import construct
from pivot import QMap,Inverse,vectors,mp,coordinates,fl,cross
from boxes import number


def hparams(z,i):
    h={k:tuple(Fr(number(v)) for v in z[k]) for k in ['c','u','s']}
    h['det']=h['u'][0]*h['s'][1]-h['u'][1]*h['s'][0]
    h.update(name=str(i),segments=1)
    return h


def strict(data,datum,pre,flight,branch,nom,frac,settings,workers,cachefile,redistribute=0.,action_budget=None):
    z,_,cuts,AB=pre
    lam,C,ampl,ph,_=geom(datum);amp=np.mean(abs(ampl))
    lo,hi,ds,_=endpoints(lam,C,ampl,ph,np.array(flight),branch)
    P=QMap(data['E']);inv=Inverse(P)
    b=len(cuts);jobs=[]
    for l,r in cuts:
        jobs.extend((i,i+1,sg,nom) for i in range(b,b+r-l) for sg in [1,-1]);b+=r-l+1
    if cachefile and Path(cachefile).exists():vals=pickle.load(open(cachefile,'rb'))
    else:
        env=dict(E=Fr(data['E']),bits=settings[0],order=settings[1],deg=2,step=Fr(settings[2]),hsets=[hparams(n,i) for i,n in enumerate(z)])
        with Pool(workers,initializer=check._init_worker,initargs=(env,)) as pool:
            vals={(i,j,sg):v for i,j,sg,v in pool.imap_unordered(ranges,jobs,chunksize=1)}
        if cachefile:pickle.dump(vals,open(cachefile,'wb'))
    b=len(cuts)
    for j,(l,r) in enumerate(cuts):
        arc=data['arcs'][j][l:r+1];n=len(arc);mid=(len(data['arcs'][j])//2)-l
        A,B=AB[j];fg=data['fixed']
        def delta_action(end,pt,v):
            fi=(j+end)%2;f=fg[fi];chart_=chart(f)
            sign=np.sign(float(coordinates(data['refs'][fi][2]-f['c'],f['u'],f['s'])[0]*coordinates(data['refs'][1-fi][-3]-f['c'],f['u'],f['s'])[1]))
            xy=chart_.inverse(fl(coordinates(pt-f['c'],f['u'],f['s'])))
            dv=np.linalg.solve(chart_.jac(xy),fl(coordinates(v,f['u'],f['s'])))
            return sign*abs(float(cross(f['u'],f['s'])))*(xy@dv[::-1])/amp
        for ss,(sg,key) in enumerate([(1,'plus'),(-1,'minus')]):
            budget=frac*(hi[j,ss]-lo[j,ss]) if action_budget is None else action_budget[j,ss]
            delta=[];Js=[];pts=[v[key] for v in arc];dd=[None]*n;dd[mid]=np.array([mp.mpf(0),mp.mpf(0)])
            for k in range(n-1):
                i=b+k;f,J=P(pts[k],True);Js.append(J)
                q=z[i+1]
                true=fl(coordinates(f-pts[k+1],q['u'],q['s']))*np.array([sg,-sg])
                cost=np.maximum(true-np.array(vals[i,i+1,sg]),1.e-27)
                # A wider margin at cheap steps limits the amount of adaptive refinement there.
                a,bb=cost+np.minimum(9*cost,2.e-18)
                M=fl(np.array([coordinates(J@v,q['u'],q['s']) for v in [z[i]['u'],z[i]['s']]]).T)
                L=np.linalg.inv(M)[1]*[-1,1]
                if L@[a,bb]<0:
                    if L[0]>0:a=max(a,-1.03*L[1]*bb/L[0])
                    elif L[1]>0:bb=max(bb,-1.03*L[0]*a/L[1])
                delta.append(sg*(q['u']*a-q['s']*bb))
            if redistribute:
                # A low-cost edge can absorb a larger clearance at a small action cost.
                # Transport the action derivative to each target corner to price the displacements.
                eye=np.eye(2);costs=np.zeros(n-1)
                g=np.array([mp.mpf(delta_action(0,pts[0],v)) for v in eye])
                for k in range(mid):
                    J=Js[k];det=cross(*J.T)
                    g=g@np.array([[J[1,1],-J[0,1]],[-J[1,0],J[0,0]]])/det
                    costs[k]=float(sg*(g@delta[k]))
                g=np.array([mp.mpf(delta_action(1,pts[-1],v)) for v in eye])
                for k in range(n-2,mid-1,-1):
                    costs[k]=float(sg*(g@delta[k]));g=g@Js[k]
                uniform=budget/costs.sum()
                relative=np.maximum(costs,1.e-20)/max(costs)
                h=np.minimum(5000.,relative**(-.62))
                low,high=0.,uniform*2
                for _ in range(45):
                    v=(high+low)/2;gains=np.maximum(redistribute*uniform,v*h)
                    if gains@costs>budget:high=v
                    else:low=v
                gains=np.maximum(redistribute*uniform,low*h)
                delta=[v*g for v,g in zip(delta,gains)]
                print('clearance multipliers',j,sg,gains.min(),gains.max(),flush=True)
            for k in range(mid,n-1):dd[k+1]=Js[k]@dd[k]-delta[k]
            for k in range(mid-1,-1,-1):dd[k]=coordinates(dd[k+1]+delta[k],*Js[k].T)
            w0=delta_action(0,pts[0],dd[0]);w1=delta_action(1,pts[-1],dd[-1])
            gap=hi[j,ss]-lo[j,ss];drift=(w0-w1)*sg
            if drift<=0:raise ValueError(('wrong drift',j,ss,w0,w1))
            factor=budget/drift
            # Balance both available local passage margins. This moves the phase-matched
            # midpoint only in the normal direction separating the two invariant manifolds.
            edge=datum['arcs'][j]
            gapvec=edge[ss,0,l+mid]-edge[ss,1,l+mid]
            shift=-factor*(w0+w1)/(2*ds[j,ss])
            corrected=[None]*n;corrected[mid]=pts[mid]+shift*gapvec
            for k in range(mid,n-1):corrected[k+1]=P(corrected[k])-factor*delta[k]
            for k in range(mid-1,-1,-1):corrected[k]=inv(corrected[k+1]+factor*delta[k])
            print('arc',j,'corner',sg,'available',gap,'cost',drift,'factor',factor,'center shift',shift,flush=True)
            if sg==1:plus=corrected
            else:minus=corrected
        for k,(p,q,v) in enumerate(zip(plus,minus,arc)):
            c=(p+q)/2;d=(p-q)/2
            u,s=vectors(dict(d=d,n=v['n']),A[k],B[k]);z[b+k]=dict(c=c,u=u,s=s)
        b+=n
    return pre


if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    p=argparse.ArgumentParser();p.add_argument('data');p.add_argument('datum');p.add_argument('case');p.add_argument('out');p.add_argument('--shapes',nargs=6,type=float,default=[1,1,0]*2);p.add_argument('--flight',nargs=2,type=int,required=True);p.add_argument('--branch',type=int,required=True);p.add_argument('--fraction',type=float,default=.8);p.add_argument('--base',type=float,default=2.e-8);p.add_argument('--pad',type=float,default=.004);p.add_argument('--k',type=int,default=150);p.add_argument('--workers',type=int,default=1);p.add_argument('--bits',type=int,default=124);p.add_argument('--order',type=int,default=22);p.add_argument('--step',default='1/4');p.add_argument('--limit',type=int,default=1300);p.add_argument('--redistribute',type=float,default=0.)
    a=p.parse_args();d=pickle.load(open(a.data,'rb'));datum=pickle.load(open(a.datum,'rb'));sp=Path(a.case+'-pre.pkl')
    if sp.exists():pre=pickle.load(open(sp,'rb'))
    else:
        pre=raw(d,np.array(a.shapes).reshape(2,3),a.base,a.pad)
        strict(d,datum,pre,a.flight,a.branch,a.k,a.fraction,(a.bits,a.order,a.step),a.workers,a.case+'-loss.pkl',a.redistribute)
        pickle.dump(pre,open(sp,'wb'))
    r=construct(d,pre,36,24,branch=a.branch,limit=a.limit,output=a.out)
    print('result',r[0] if r else None,flush=True)
