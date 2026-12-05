"""Allocate four action displacements from derivatives of the true multiple-return map."""
import argparse,pickle,warnings
from pathlib import Path
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
from affine_passage import fitarm
from allocate_ends import Motion
from physical_passages import seed_model,parts,transplant,write_candidate
from audit import read_cert
from qmap import QMap,fl,coordinates
from diagonal_data import Inverse

def optimize(g,M,pre,idx):
    P=QMap(g['E']);ar=parts(pre);deltas=[parts(M.apply(v.reshape(2,2)*1.e-5)) for v in np.eye(4)]
    rows=[[],[]];rhs=[[],[]];sgn=np.array([1,-1])
    for j,(ia,ib) in enumerate(idx):
        h=1-j;k=[101,98][j]-(pre[2][h][1]-ib-len(g['refs'][h])//2+len(g['refs'][j])//2-pre[2][j][0]-ia)
        for back in [0,1]:
            src=(h,-ib-1) if not back else (j,ia);tar=(j,ia) if not back else (h,-ib-1)
            q=ar[src[0]][src[1]];z=ar[tar[0]][tar[1]]
            ss=[v[src[0]][src[1]] for v in deltas];tt=[v[tar[0]][tar[1]] for v in deltas]
            for m in ([k,k+1] if not j else [k]):
                for side in [-1.,1.]:
                    for t in [-1.,0.,1.]:
                        a,b=(side,t) if not back else (t,side)
                        p=q['c']+a*q['u']+b*q['s']
                        if back:y,J=P(p*sgn,True,halves=2*m);y=y*sgn;J=sgn[:,None]*J*sgn
                        else:y,J=P(p,True,halves=2*m)
                        ab=coordinates(y-z['c'],z['u'],z['s']);sg=np.sign(float(ab[back]))
                        deriv=[]
                        for u,v in zip(ss,tt):
                            dv=(u['c']-q['c'])+a*(u['u']-q['u'])+b*(u['s']-q['s'])
                            dy=(v['c']-z['c'])+ab[0]*(v['u']-z['u'])+ab[1]*(v['s']-z['s'])
                            deriv.append(float(coordinates(J@dv-dy,z['u'],z['s'])[back])*sg)
                        rows[j].append(deriv);rhs[j].append(float(sg*ab[back]-1))
    out=[]
    for weight in [.8,.3,1.8,.1,3.5]:
        A=np.vstack([rows[0],np.array(rows[1])*weight]);b=np.r_[rhs[0],np.array(rhs[1])*weight]
        o=linprog(np.r_[np.zeros(4),-1],A_ub=np.column_stack([-A,np.ones(len(b))]),b_ub=b,bounds=[(-15,15)]*4+[(-.1,.05)],method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-10})
        if o.success:
            delta=o.x[:4];actual=[min(np.array(h)+np.array(r)@delta) for h,r in zip(rhs,rows)]
            print('macro physical balance',weight,actual,'shift',delta*1e-5,flush=True);out.append((delta*1e-5,actual))
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser();[p.add_argument(f) for f in ['geo','datum','pre','out']];p.add_argument('--workers',type=int,default=1);p.add_argument('--weights-only',action='store_true');p.add_argument('--reference',default='trials/mfix5277');a=p.parse_args()
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    g,d,pr=[pickle.load(open(f,'rb')) for f in [a.geo,a.datum,a.pre]]
    M=Motion(g,d,pr);old=pickle.load(open('trials/c0529-ch.pkl','rb'));cert=read_cert('trials/ready0529')
    shifts=optimize(g,M,pr,[(13,15),(15,13)])
    pickle.dump(shifts,open(a.out+'-shifts.pkl','wb'))
    if a.weights_only:raise SystemExit
    for dx,mar in shifts:
        if min(mar)<2e-8:continue
        pt=M.apply(dx.reshape(2,2));arms=[]
        for j in [0,1]:
            def seeds():
                yield transplant(old,g,parts(pt),cert,j,*[(13,16),(11,15)][j])
                for ia,ib in ([(13,15),(12,15),(12,16),(14,15),(12,17)] if not j else [(15,13),(17,10),(16,12),(11,15),(13,15)]):
                    r=seed_model(g,pt,j,ia,ib)
                    if r:yield r
            ans=fitarm(g,pt,j,seeds(),0,3e-9)
            if ans is None:break
            pt,arm=ans;arms.append(arm)
        if len(arms)==2 and write_candidate(g,pt,arms,a.out,a.workers,a.reference if Path(a.reference,'certificate.json').is_file() and Path(a.reference)!=Path(a.out) else None):break
