"""Re-examine numerical face dimension for type-B words (the first W run reported ranks 2-5
while the exact linear space L_w containing F_w is 1-dim): sample with tight Clarabel settings,
report singular values and solver status."""
import numpy as np, itertools, json, sys
import cvxpy as cp
sys.path.insert(0,'.')
from mub_struct import PHI, build
rays=build(PHI); R={(x,i):a for (x,i,a) in rays}
words=list(itertools.product(range(3),repeat=4)); wt=json.load(open('struct.json'))['wtype']
def perpB(a):
    u,s,vh=np.linalg.svd(a.conj().reshape(1,3)); return vh[1:].conj().T
rng=np.random.default_rng(7)
Bw=[k for k in range(81) if wt[k]=='B']
for k in Bw[:6]:
    wd=words[k]; samp=[]; stats=[]
    for trial in range(12):
        M=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); M=M+M.conj().T
        Y=cp.Variable((3,3),hermitian=True)
        cons=[cp.real(cp.trace(Y))==0, Y<<np.eye(3), Y>>-np.eye(3)]
        cons+=[perpB(R[(x,wd[x])]).conj().T@Y@perpB(R[(x,wd[x])])>>0 for x in range(4)]
        p=cp.Problem(cp.Maximize(cp.real(cp.trace(M@Y))),cons)
        try: p.solve(solver=cp.CLARABEL,tol_gap_abs=1e-11,tol_gap_rel=1e-11,tol_feas=1e-11)
        except Exception as e: stats.append('fail'); continue
        stats.append(round(p.value,8))
        if p.value>1e-6: samp.append(Y.value/np.linalg.norm(Y.value))
    A=np.array([np.concatenate([f.real.ravel(),f.imag.ravel()]) for f in samp]) if samp else np.zeros((1,18))
    sv=np.linalg.svd(A,compute_uv=False)
    print(wd,'values:',stats,' normalized-sample singular values:',np.round(sv[:4],8))
