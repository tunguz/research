"""Realizations just OUTSIDE the triangle condition (delta<0) at fixed s3, delta -> 0-.  If exact
realizations exist for delta_n -> 0-, compactness of U(3)^5 gives an exact realization at the
edge point (closed zero set).  Fixed-state trf multistart, stop at res2 < 1e-26."""
import sys,time,json,numpy as np
sys.dont_write_bytecode=True
import full342 as F
out=[]; t=time.time()
for s3 in (1/26,0.0668):
    for d in (-1e-2,-1e-3,-1e-4,-1e-5,-1e-6):
        best=(np.inf,None); k=0
        for k in range(40):
            try: c,x=F.solve(d,123000+k,nfev=3000,fixed_s3=s3)
            except Exception: continue
            if c<best[0]: best=(c,x)
            if c<1e-26: break
        V=(best[1][:45]+1j*best[1][45:90]).reshape(15,3)
        e1=V[13]/np.linalg.norm(V[13])
        row={'s3':s3,'delta':d,'min_res2':best[0],'starts':k+1,'1-|E1_3|^2':float(1-abs(e1[2])**2),'t':time.time()-t}
        out.append(row); print(row,flush=True)
        json.dump(out,open('outside_approach.json','w'),indent=1)
