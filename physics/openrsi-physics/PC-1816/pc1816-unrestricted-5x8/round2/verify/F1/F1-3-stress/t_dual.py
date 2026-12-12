"""Dual (separating) certificates for exterior points: for an unexcludable word w at G,
find Z with V_a^dag Z V_a >= 0 (a in w) and Tr(Z G) < 0; robustify Z -> Z + delta I."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import time, json, numpy as np
from ind import *
Fq = Fourier()
I3=np.eye(3)/3
z0=-(np.sqrt(21)-3)/20; z8=(2*np.sqrt(3)-3)/10
pts={'d334':np.diag([.3,.3,.4]),'X0':np.array([[.3,z0,0],[z0,.3,0],[0,0,.4]]),
     'X8':np.array([[.3,z8,0],[z8,.3,0],[0,0,.4]]),'X10':np.diag([4,3,4])/11}
tests=[]
for g in [0.2999,0.29999]: tests.append(('seg_g=%.5f'%g,np.diag([g,g,1-2*g]).astype(complex)))
for g in [0.33334,0.3334]: tests.append(('seg_g=%.5f'%g,np.diag([g,g,1-2*g]).astype(complex)))
for nm,G in pts.items():
    for s in [1.00002,1.0002]:
        tests.append(('%s_x%.5f'%(nm,s), I3+s*(G.astype(complex)-I3)))
out={}
for nm,G in tests:
    bad,dmax=Fq.scan(G,tol=1e-9)
    certs=[]
    for r,i in bad[:4]:
        w=Fq.words[i]
        val,Z,mn=Fq.dual_cert(w,G)
        delta=max(0.0,-mn)+1e-12
        val_rob=float(np.real(np.trace((Z+delta*np.eye(3))@G)))
        # recheck compressions of robust Z
        mins=[np.linalg.eigvalsh(perp_basis(Fq.rays[x][o]).conj().T@(Z+delta*np.eye(3))@perp_basis(Fq.rays[x][o])).min() for x,o in enumerate(w)]
        certs.append({'word':list(w),'primal_resid':r,'dual_val':val,'min_comp_eig':mn,'robust_val':val_rob,'robust_min_comp':float(min(mins)),'certified':bool(val_rob<0 and min(mins)>=0)})
    out[nm]={'n_unexcl':len(bad),'certs':certs}
    print(nm,'unexcl',len(bad),[('%.2e'%c['robust_val'],c['certified']) for c in certs],flush=True)
json.dump(out,open('t_dual.json','w'),indent=1)
