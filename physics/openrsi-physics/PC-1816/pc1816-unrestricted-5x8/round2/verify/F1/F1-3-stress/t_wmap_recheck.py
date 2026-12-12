"""Recompute all 250 support values of w_map.jsonl with the full 2187-word SDP (independent code)
and re-verify each reported maximiser with the independent per-word test."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import time, json, numpy as np
from ind import *
Fq = Fourier()
def gm():
    L=[]
    for i in range(3):
        for j in range(i+1,3):
            M=np.zeros((3,3),complex); M[i,j]=M[j,i]=1; L.append(M)
            M=np.zeros((3,3),complex); M[i,j]=-1j; M[j,i]=1j; L.append(M)
    L.append(np.diag([1,-1,0]).astype(complex)); L.append(np.diag([1,1,-2]).astype(complex)/np.sqrt(3))
    return L
L=gm()
src='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape/w_map.jsonl'
recs=[json.loads(l) for l in open(src)]
out=open('t_wmap_recheck.jsonl','w')
t0=time.time()
for r in recs:
    c=np.array(r['D_coords'])
    D=sum(c[k]*L[k] for k in range(8))/2
    st,G,obj=Fq.support(-D)
    h=-obj
    Gt=np.array([[complex(*z) for z in row] for row in r['G']])
    bad,dmax=Fq.scan(Gt,tol=1e-7)
    bad2,dmax2=Fq.scan(G,tol=1e-7)
    ev=np.linalg.eigvalsh(G)
    rec={'idx':r['idx'],'kind':r['kind'],'h_track':r['h_raw'],'h_full':h,'diff':h-r['h_raw'],'status':st,
         'track_maximiser_unexcl':len(bad),'track_maximiser_maxresid':dmax,'my_maximiser_unexcl':len(bad2),'my_maximiser_maxresid':dmax2,
         'eig_my':ev.tolist(),'eig_track':r['eig'],'G_my':[[[float(z.real),float(z.imag)] for z in row] for row in G]}
    out.write(json.dumps(rec)+'\n'); out.flush()
    print(r['idx'],r['kind'],'h_track %.8f h_full %.8f diff %.1e'%(r['h_raw'],h,h-r['h_raw']),st,'trackG unexcl',len(bad),'%.1e'%dmax,'myG unexcl',len(bad2),'%.0fs'%(time.time()-t0),flush=True)
