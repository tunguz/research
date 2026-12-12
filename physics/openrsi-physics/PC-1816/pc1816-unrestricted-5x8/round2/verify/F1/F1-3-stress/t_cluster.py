"""Cluster my full-W maximisers (t_wmap_recheck.jsonl) up to the order-72 group at several tolerances."""
import os, json
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import numpy as np
from ind import *
Fq=Fourier(); grp=monomial_group(Fq.rays)
recs=[json.loads(l) for l in open('t_wmap_recheck.jsonl')]
Gs=[np.array([[complex(*z) for z in row] for row in r['G_my']]) for r in recs]
def act(U,cj,G): return U@(np.conj(G) if cj else G)@U.conj().T
out={}
for tol in [2e-5,1e-4,1e-3]:
    reps=[]
    for G in Gs:
        if not any(np.linalg.norm(act(U,cj,G)-R)<tol for R in reps for U,cj,P,ph in grp):
            reps.append(G)
    out['%g'%tol]=len(reps)
ev=np.array([r['eig_my'] for r in recs])
out['n']=len(recs); out['eig_min']=float(ev[:,0].min()); out['eig_max']=float(ev[:,2].max())
out['max_abs_diff_support']=float(max(abs(r['diff']) for r in recs))
out['all_my_maximisers_in_W']=all(r['my_maximiser_unexcl']==0 for r in recs)
out['track_maximisers_with_resid_gt_1e-7']=sum(1 for r in recs if r['track_maximiser_unexcl']>0)
out['track_maximiser_max_resid']=float(max(r['track_maximiser_maxresid'] for r in recs))
out['all_status']=sorted(set(r['status'] for r in recs))
print(json.dumps(out))
json.dump(out,open('t_cluster.json','w'),indent=1)
