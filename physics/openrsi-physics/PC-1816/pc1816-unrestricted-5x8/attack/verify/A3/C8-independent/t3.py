import sys,time,json,numpy as np
sys.dont_write_bytecode=True
from full342 import *
from multiprocessing import Pool
def job(a):
    delta,s3,seed,nfev=a
    try:
        c,x=solve(delta,seed,nfev=nfev,fixed_s3=s3)
    except Exception:
        c=float("inf")
    return delta,s3,c
if __name__=='__main__':
    pts=[(1e-2,s3) for s3 in (0.0385,0.03,0.02,0.01,0.005,0.002)]+[(1e-1,s3) for s3 in (0.02,0.01,0.005)]
    jobs=[(d,s,5000+k,2500) for d,s in pts for k in range(8)]
    out={}
    t=time.time()
    with Pool(2) as p:
        for d,s,c in p.imap_unordered(job,jobs):
            out.setdefault((d,s),[]).append(c)
    res=[{'delta':d,'s3':s,'min_res2':min(v),'n':len(v)} for (d,s),v in sorted(out.items())]
    for r in res: print(r,flush=True)
    print('time',time.time()-t)
    json.dump(res,open('below2m_probe.json','w'),indent=1)
