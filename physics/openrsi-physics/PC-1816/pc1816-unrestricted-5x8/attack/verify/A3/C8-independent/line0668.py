"""Independent re-run of the track's s3 = 0.0668 line (fixed states inside the region)."""
import sys,time,json,numpy as np
sys.dont_write_bytecode=True
import full342 as F
out=[]; t=time.time()
for d in (1e-2,1e-3,1e-4,1e-5):
    best=np.inf
    for k in range(int(sys.argv[1])):
        try: c,x=F.solve(d,606000+k,nfev=4000,fixed_s3=0.0668)
        except Exception: continue
        best=min(best,c)
    row={'s3':0.0668,'delta':d,'min_res2':best,'res2_over_delta2':best/d**2,'t':time.time()-t}
    out.append(row); print(row,flush=True); json.dump(out,open('line0668.json','w'),indent=1)
