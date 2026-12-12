"""Fixed-state minimal residual at further s3 values along the triangle edge (inside the region)."""
import sys,time,json,numpy as np
sys.dont_write_bytecode=True
import full342 as F
s3=float(sys.argv[1]); starts=int(sys.argv[2]); out=[]; t=time.time()
for d in (1e-2,1e-3):
    best=np.inf
    for k in range(starts):
        try: c,x=F.solve(d,707000+k,nfev=4000,fixed_s3=s3)
        except Exception: continue
        best=min(best,c)
    row={'s3':s3,'delta':d,'min_res2':best,'res2_over_delta2':best/d**2,'pred_2.06_s3^4':2.06*s3**4,'t':time.time()-t}
    out.append(row); print(row,flush=True); json.dump(out,open(f'line_s3_{s3}.json','w'),indent=1)
