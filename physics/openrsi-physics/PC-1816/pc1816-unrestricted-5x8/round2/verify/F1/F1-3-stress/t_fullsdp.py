import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import time, json, numpy as np
from ind import *
Fq = Fourier()
E33=np.diag([0,0,1.0]).astype(complex)
out={}
for nm,D in [('min_G33',E33),('max_G33',-E33)]:
    t=time.time()
    st,G,obj=Fq.support(D)
    val=float(np.real(np.trace(D@G)))
    bad,dmax=Fq.scan(G,tol=1e-7)
    print(nm,st,'obj',obj,'G33',G[2,2].real,'eig',np.linalg.eigvalsh(G),'unexcl at maximiser',len(bad),'maxresid %.2e'%dmax,'%.1fs'%(time.time()-t),flush=True)
    out[nm]={'status':st,'obj':obj,'G33':float(G[2,2].real),'G':[[ [float(z.real),float(z.imag)] for z in r] for r in G],'n_unexcl':len(bad),'maxresid':dmax,'time':time.time()-t}
json.dump(out,open('t_fullsdp.json','w'),indent=1)
