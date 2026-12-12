"""Outside Astra's 2m bound but inside the strict triangle condition: fixed delta>0, s3 free in
[lo, 1/26] with s2 = 1 - s3 + delta <= 1 (needs s3 >= delta).  Single process, checkpointed."""
import sys,time,json,numpy as np
sys.dont_write_bytecode=True
import full342 as F
from scipy.optimize import least_squares
def solve_box(delta,lo,hi,seed,nfev):
    rng=np.random.default_rng(seed)
    z0=F.random_start(rng,delta,rng.uniform(lo,hi))
    lb=np.full(91,-np.inf); ub=np.full(91,np.inf); lb[90],ub[90]=lo,hi
    fun=lambda z:F.resid_jac(z,delta,False); jac=lambda z:F.resid_jac(z,delta,True)[1]
    sol=least_squares(fun,z0,jac=jac,bounds=(lb,ub),method='trf',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=nfev)
    r=fun(sol.x); return float(np.sum(r**2)),float(sol.x[90]),sol.x
if __name__=='__main__':
    cases=[(1e-2,0.01,1/26),(1e-3,0.002,1/26),(3e-2,0.03,1/26)]
    starts=int(sys.argv[1]); nfev=int(sys.argv[2]); out=[]; t=time.time()
    for d,lo,hi in cases:
        best=(np.inf,None,None)
        for k in range(starts):
            try: c,s3,x=solve_box(d,lo,hi,91000+k,nfev)
            except Exception: continue
            if c<best[0]: best=(c,s3,x)
            if c<1e-24: break
        row={'delta':d,'s3_range':[lo,hi],'min_res2':best[0],'s3_at_min':best[1],'starts_run':k+1,'z':best[2].tolist()}
        out.append(row); print({k_:v for k_,v in row.items() if k_!='z'},flush=True)
        json.dump({'nfev':nfev,'time':time.time()-t,'rows':out},open('below2m.json','w'))
    print('time',time.time()-t)
