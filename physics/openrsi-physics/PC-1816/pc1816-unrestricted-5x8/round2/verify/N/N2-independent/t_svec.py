import numpy as np, scipy.sparse as sp, clarabel
from mylib import SVEC4, SVEC6, hv, hm
# min p s.t. Q=[[p, x+iy],[x-iy, s]] PSD, s=1, x=0.6, y=0.8  -> p >= 1
nv=4
A=[]; b=[]; cones=[]
Aeq=np.zeros((3,4)); Aeq[0,1]=1; Aeq[1,2]=1; Aeq[2,3]=1
A.append(Aeq); b.append(np.array([1.0,0.6,0.8])); cones.append(clarabel.ZeroConeT(3))
A.append(-SVEC4); b.append(np.zeros(10)); cones.append(clarabel.PSDTriangleConeT(4))
st=clarabel.DefaultSettings(); st.verbose=False
sol=clarabel.DefaultSolver(sp.csc_matrix((4,4)), np.array([1.,0,0,0]), sp.csc_matrix(np.vstack(A)), np.concatenate(b), cones, st).solve()
print('expect p=1:', sol.status, sol.x)
# SVEC6 test: max t s.t. H - t I PSD for random Hermitian H -> lambda_min
rng=np.random.default_rng(1); X=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); H=X+X.conj().T
# variable t: s = SVEC6 (hv(H) - t hv(I)) in PSD
A1=(SVEC6@hv(np.eye(3)))[:,None]; b1=SVEC6@hv(H)
sol=clarabel.DefaultSolver(sp.csc_matrix((1,1)), np.array([-1.]), sp.csc_matrix(A1), b1, [clarabel.PSDTriangleConeT(6)], st).solve()
print('lam_min', np.linalg.eigvalsh(H)[0], 'sdp', sol.x)
