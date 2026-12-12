import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import time, json, numpy as np
from ind import *
Fq = Fourier()
# compare with track's ray set (printed rows): every ray of ours should be a ray of theirs, basis by basis
# group
t=time.time()
grp = monomial_group(Fq.rays)
print('monomial group (12th-root phases allowed) order', len(grp), '%.1fs'%(time.time()-t))
# distinct actions on G
acts=set()
rng=np.random.default_rng(1)
X=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); X=X+X.conj().T
keys=[]
for U,cj,P,ph in grp:
    Y=U@(np.conj(X) if cj else X)@U.conj().T
    keys.append(tuple(np.round(hv(Y),8)))
print('distinct actions on Hermitian matrices', len(set(keys)))
print('phase exponents (12ths) used:', sorted(set(ph for _,_,_,ph in grp)))
print('perms used:', sorted(set(P for _,_,P,_ in grp)))
# fixed space of group: average of random Hermitian
avg=np.zeros((3,3),complex)
for U,cj,P,ph in grp:
    avg+=U@(np.conj(X) if cj else X)@U.conj().T
avg/=len(grp)
print('group average of random Hermitian X:\n', np.round(avg,6))
# dimension of fixed space: project basis
Bs=[vh(e) for e in np.eye(9)]
Pm=np.zeros((9,9))
for k,E in enumerate(Bs):
    a=np.zeros((3,3),complex)
    for U,cj,P,ph in grp:
        a+=U@(np.conj(E) if cj else E)@U.conj().T
    Pm[:,k]=hv(a/len(grp))
print('rank of group-averaging projector on Hermitian 3x3:', np.linalg.matrix_rank(Pm, tol=1e-9))
# MU structure: which bases are MU to all others
R=Fq.rays
for x in range(7):
    mu_all=True
    for y in range(7):
        if y==x: continue
        ov=np.array([[abs(np.vdot(a,b))**2 for b in R[y]] for a in R[x]])
        if not np.allclose(ov,1/3,atol=1e-12): mu_all=False
    print('basis',x,'MU to all others:',mu_all)
# timing of word_dist
G=np.eye(3)/3
t=time.time()
for i in range(50):
    r=Fq.word_dist(Fq.words[i],G)
print('50 word solves %.2fs'%(time.time()-t), r)
