import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import time, json, numpy as np
from ind import *
Fq = Fourier()
I3=np.eye(3)/3
res={}
def rec(name,G,tol=1e-7):
    t=time.time()
    bad,dmax=Fq.scan(G,tol=tol)
    ev=np.linalg.eigvalsh(G)
    r={'n_unexcludable':len(bad),'max_resid':dmax,'top':[(float(a),int(b)) for a,b in bad[:5]],'eig':ev.tolist()}
    res[name]=r
    print(name,'unexcl',len(bad),'maxresid %.2e'%dmax,'eig',np.round(ev,5),'%.1fs'%(time.time()-t),flush=True)
    return bad
rec('I3',I3)
for g in [0.28,0.29,0.295,0.299,0.2999,0.29999,0.3,0.30001,0.31,0.32,0.33,0.3333,1/3,0.33334,0.3334,0.334,0.34,0.35]:
    rec('seg_g=%.6f'%g,np.diag([g,g,1-2*g]).astype(complex))
z0=-(np.sqrt(21)-3)/20; z8=(2*np.sqrt(3)-3)/10
pts={'d334':np.diag([.3,.3,.4]),'X0':np.array([[.3,z0,0],[z0,.3,0],[0,0,.4]]),
     'X8':np.array([[.3,z8,0],[z8,.3,0],[0,0,.4]]),'X10':np.diag([4,3,4])/11}
for nm,G in pts.items():
    G=G.astype(complex)
    for s in [0.99,0.998,0.9998,1.0,1.00002,1.0002,1.002,1.02]:
        rec('%s_x%.5f'%(nm,s), I3+s*(G-I3))
json.dump(res,open('t_points.json','w'),indent=1)
