"""Complete selected pairs using cutting planes and rational vectors within each shared plane."""
import argparse,gzip,itertools,json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import build as b

def rational_ray(co):
    z=co[1]/co[0] if abs(co[0])>1e-12 else None
    if z is None:return 0,1,0
    d=max(1,round(1000000/max(1,abs(z))))
    return d,round(d*z.real),round(d*z.imag)
def refine(row):
    a,v,_,_=row
    lines,planes=b.eligible(a,v);keys=b.all_columns(lines,planes);A=b.A[keys];g=b.G
    for _ in range(120):
        lp=linprog(np.linspace(.1,.9,len(keys)),A_eq=A.T,b_eq=g,
                   bounds=(0,None),method='highs',options={'primal_feasibility_tolerance':1e-10})
        if lp.success:
            idx=np.flatnonzero(lp.x>1e-9)
            if len(idx)==9 and np.min(lp.x[idx])>1e-8:return [a,v,'p',[keys[k] for k in idx]]
            if len(idx)<=9 and all(isinstance(keys[k],int) for k in idx):return [a,v,'b',[keys[k] for k in idx]]
        dl=linprog(g,A_ub=-A,b_ub=np.zeros(len(A)),bounds=(-1,1),method='highs',options={'dual_feasibility_tolerance':1e-10})
        if not dl.success:break
        h=dl.x;m=h[:3].sum()/3; H=b.hmat(h); extra=[]
        for j in planes:
            vals,basis=np.linalg.eigh(b.Q[j].conj().T@H@b.Q[j])
            if vals[0] < -1e-10:
                d,r,i=rational_ray(basis[:,0]);k=[j,d,r,i]
                if k not in keys:
                    keys.append(k);extra.append(b.atom(b.Q[j]@np.array([d,r+1j*i])))
        if not extra:
            if m < -1e-7:
                h[:3]-=m/2
                return [a,v,'d',np.rint(h*1e10).astype('int64').tolist()]
            break
        A=np.vstack((A,extra))
    # Deterministic dense search, chiefly for single-word boundary decompositions.
    candidates=[(d,x,y) for d in (1,2,4,8) for x in range(-12,13) for y in range(-12,13)]
    for j in planes:
        new=[k for k in candidates if [j,*k] not in keys]
        keys.extend([j,*k] for k in new)
        A=np.vstack([A,*[b.atom(b.Q[j]@np.array([d,r+1j*i])) for d,r,i in new]])
    for attempt in range(4):
        lp=linprog(np.random.default_rng(attempt+5).random(len(keys)),A_eq=A.T,b_eq=g,bounds=(0,None),method='highs')
        if lp.success:
            idx=np.flatnonzero(lp.x>1e-9)
            if len(idx)==9 and min(lp.x[idx])>1e-8:return [a,v,'p',[keys[k] for k in idx]]
    return row

if __name__=='__main__':
    par=argparse.ArgumentParser(description=__doc__);par.add_argument('seed',type=int);par.add_argument('--workers',type=int,default=4);args=par.parse_args()
    b.setup(args.seed)
    path=Path(__file__).with_name(f'seed-{args.seed}.json.gz')
    raw=json.loads(gzip.decompress(path.read_bytes()));jobs=[r for r in raw if r[2]=='?']
    with ProcessPoolExecutor(max_workers=args.workers,mp_context=get_context('fork')) as ex:
        new={(a,v):[a,v,k,d] for a,v,k,d in ex.map(refine,jobs,chunksize=2)}
    raw=[new.get(tuple(r[:2]),r) for r in raw]
    path.write_bytes(gzip.compress(json.dumps(raw,separators=(',',':')).encode(),mtime=0))
    print(args.seed,Counter(r[2] for r in new.values()),flush=True)
