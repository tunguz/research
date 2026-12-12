"""Explicit POVMs for the maximal excludable sets found by mub_cover.py; verify by direct
evaluation of inner products (no solver trust): sum v v^H = I and every element kills every word."""
import numpy as np, itertools, json, sys
import cvxpy as cp
sys.path.insert(0,'.')
from mub_struct import PHI, build, special_lines
rays=build(PHI); sp=special_lines(rays)
R={(x,i):a for (x,i,a) in rays}
words=list(itertools.product(range(3),repeat=4))
S=json.load(open('struct.json')); wt=S['wtype']
C=json.load(open('cover_result.json'))
def perpB(a):
    u,s,vh=np.linalg.svd(a.conj().reshape(1,3)); return vh[1:].conj().T
planes=[(x,i) for (x,i,a) in rays]
Zs=[[(x,i) for (x,i,a) in rays if abs(np.vdot(a,v))<1e-9] for v in sp]
def kills(v,wd,tol=1e-9):
    v=v/np.linalg.norm(v); return min(abs(np.vdot(R[(x,wd[x])],v)) for x in range(4))<tol
allsel=[int(t) for t in C['int_sel']]
report=[]
covered=[0]*81
for T in [int(t) for t in C['maximal']]:
    Tw=[words[k] for k in range(81) if (T>>k)&1]
    Epl=[L for L in planes if all(wd[L[0]]==L[1] for wd in Tw)]
    Evec=[j for j,v in enumerate(sp) if all(any(wd[x]==i for (x,i) in Zs[j]) for wd in Tw)]
    kind=lambda j: 'MUB'+str(Zs[j]) if len(Zs[j])==2 else 'SIC'
    # primal: maximize margin so that the solution is interior when possible
    X={L:cp.Variable((2,2),hermitian=True) for L in Epl}; c=cp.Variable(len(Evec),nonneg=True); lam=cp.Variable()
    Bs={L:perpB(R[L]) for L in Epl}
    Sg=sum([Bs[L]@X[L]@Bs[L].conj().T for L in Epl],np.zeros((3,3)))+sum([c[k]*np.outer(sp[j],sp[j].conj()) for k,j in enumerate(Evec)],np.zeros((3,3)))
    cons=[Sg==np.eye(3)]+[X[L]>>lam*np.eye(2) for L in Epl]+[c>=lam]
    p=cp.Problem(cp.Maximize(lam),cons); p.solve(solver=cp.CLARABEL)
    vecs=[]
    for L in Epl:
        ev,U=np.linalg.eigh(X[L].value)
        for e,u in zip(ev,U.T):
            if e>1e-10: vecs.append(np.sqrt(e)*(Bs[L]@u))
    for k,j in enumerate(Evec):
        if c.value[k]>1e-10: vecs.append(np.sqrt(c.value[k])*sp[j])
    resid=np.linalg.norm(sum(np.outer(v,v.conj()) for v in vecs)-np.eye(3))
    allkill=all(kills(v,wd) for v in vecs for wd in Tw)
    # recompute the excluded set of the constructed POVM over all 81 words
    excl=[k for k in range(81) if all(kills(v,words[k]) for v in vecs)]
    for k in excl: covered[k]+=1 if T in allsel else 0
    rec=dict(size=len(Tw),nA=sum(wt[k]=='A' for k in excl),nB=sum(wt[k]=='B' for k in excl),
             planes=Epl,vectors=[kind(j) for j in Evec],n_outcomes=len(vecs),resid=float(resid),
             all_elements_kill_T=allkill,excl_size_recomputed=len(excl),margin_lam=float(lam.value))
    report.append(rec); print(rec)
print('all 81 words covered by the 12 selected POVMs:',all(x>0 for x in covered),' coverage multiplicities A:',
      sorted(set(covered[k] for k in range(81) if wt[k]=='A')),' B:',sorted(set(covered[k] for k in range(81) if wt[k]=='B')))
json.dump(report,open('povms_check.json','w'),indent=1,default=str)
