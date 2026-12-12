"""Own multistart inside the admissible region: fixed triangle slack delta>0, s3 free in
[max(1/26,delta),(1+delta)/2] (so 1=s1>=s2>=s3>=1/26), trf with bounds.  Checkpoints JSON."""
import sys,time,json,numpy as np
sys.dont_write_bytecode=True
import full342 as F
from scipy.optimize import least_squares
from multiprocessing import Pool
def solve_box(delta,seed,nfev):
    rng=np.random.default_rng(seed)
    lo,hi=max(1/26,delta),(1+delta)/2
    z0=F.random_start(rng,delta,rng.uniform(lo,hi))
    lb=np.full(91,-np.inf); ub=np.full(91,np.inf); lb[90],ub[90]=lo,hi
    fun=lambda z:F.resid_jac(z,delta,False); jac=lambda z:F.resid_jac(z,delta,True)[1]
    sol=least_squares(fun,z0,jac=jac,bounds=(lb,ub),method='trf',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=nfev)
    r=fun(sol.x); return float(np.sum(r**2)),float(sol.x[90])
def job(a):
    d,sd,nfev=a
    try: c,s3=solve_box(d,sd,nfev)
    except Exception: c,s3=float('inf'),None
    return d,sd,c,s3
if __name__=='__main__':
    deltas=[0.2,0.4,0.7,0.95]; starts=int(sys.argv[1]); nfev=int(sys.argv[2])
    jobs=[(d,88000+1000*i+k,nfev) for i,d in enumerate(deltas) for k in range(starts)]
    out={str(d):[] for d in deltas}; t=time.time()
    with Pool(2) as p:
        for n,(d,sd,c,s3) in enumerate(p.imap_unordered(job,jobs)):
            out[str(d)].append({'seed':sd,'res2':c,'s3':s3})
            if n%10==9:
                json.dump({'starts':starts,'nfev':nfev,'time':time.time()-t,'runs':out},open('region_multistart_large.json','w'))
    summ={d:min(v,key=lambda r:r['res2']) for d,v in out.items()}
    json.dump({'starts':starts,'nfev':nfev,'time':time.time()-t,'best':summ,'runs':out},open('region_multistart_large.json','w'),indent=0)
    for d,b in summ.items(): print(d,b,'res2/delta^2=',b['res2']/float(d)**2,flush=True)
    print('time',time.time()-t)
