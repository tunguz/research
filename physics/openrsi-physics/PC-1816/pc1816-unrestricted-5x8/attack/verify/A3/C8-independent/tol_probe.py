"""Operational check of the loop's acceptance rule (TOL=1e-20 on squared residual, INTERIOR slack
1e-8): least residual at admissible states s=(1, 25/26+delta, 1/26), delta slightly above 1e-8.
If res2 < 1e-20 there, the loop's own criterion would have counted core 342 as realized inside."""
import sys,time,json,numpy as np
sys.dont_write_bytecode=True
import full342 as F
from red342 import polar, full_check
out=[]; t=time.time()
for d in (1e-6,1e-7,4e-8,2e-8,1.2e-8):
    best=(np.inf,None)
    for k in range(int(sys.argv[1])):
        try: c,x=F.solve(d,555000+k,nfev=5000,fixed_s3=1/26)
        except Exception: continue
        if c<best[0]: best=(c,x)
    x=best[1]; V=(x[:45]+1j*x[45:90]).reshape(15,3); g,_=F.gvec(1/26,d)
    U=[polar(V[3*k:3*k+3].T) for k in range(5)]
    em,od=full_check(U,g)
    row={'delta':d,'s':[1.0,1-1/26+d,1/26],'min_res2':best[0],'res2_over_delta2':best[0]/d**2,
         'below_TOL_1e-20':bool(best[0]<1e-20),'slack_above_INTERIOR_1e-8':bool(d>1e-8),
         'max_edge_after_polar':em,'orth_after_polar':od,'t':time.time()-t}
    out.append(row); print(row,flush=True)
    json.dump(out,open('tol_probe.json','w'),indent=1)
