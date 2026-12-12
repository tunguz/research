"""Excludability of every closed word set at G (default I) via a dual SDP:
   val(E) = min Tr(Y) s.t. Y|_{plane L} >= 0 (L in E), v^H Y v >= 0 (v in E), -I<=Y<=I.
   val = 0  <=> I in cone(E) (T excludable);  val < 0 gives a certificate Y.
Certificates/feasible sets are reused by monotonicity. Then fractional cover (LP) and
integer cover (MILP) over the maximal excludable sets."""
import numpy as np, itertools, json, sys, time
import cvxpy as cp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
sys.path.insert(0,'.')
from mub_struct import PHI, build, special_lines

def main():
    t0=time.time()
    rays=build(PHI); sp=special_lines(rays)
    S=json.load(open('struct.json'))
    words=[tuple(x) for x in S['words']]; wt=S['wtype']; Wn=len(words)
    closed=[int(s) for s in S['closed']]
    # elements
    planes=[(x,i,a) for (x,i,a) in rays]
    kill=[]
    for (x,i,a) in planes:
        kill.append(sum(1<<k for k,wd in enumerate(words) if wd[x]==i))
    Zs=[]
    for v in sp:
        z=[(x,i) for (x,i,a) in rays if abs(np.vdot(a,v))<1e-9]; Zs.append(z)
        kill.append(sum(1<<k for k,wd in enumerate(words) if any(wd[x]==i for (x,i) in z)))
    nE=len(kill)
    def Eof(T): return sum(1<<e for e in range(nE) if (kill[e]&T)==T)
    # orthonormal bases of planes a^perp
    Bs=[]
    for (x,i,a) in planes:
        u,s,vh=np.linalg.svd(a.conj().reshape(1,3)); Bs.append(vh[1:].conj().T)  # 3x2, columns orth to a
        assert np.allclose(a.conj()@Bs[-1],0)
    G=np.eye(3)
    # DPP problem
    Y=cp.Variable((3,3),hermitian=True)
    on=cp.Parameter(nE,nonneg=True)
    cons=[Y<<np.eye(3), Y>>-np.eye(3)]
    for L in range(12):
        Bm=Bs[L]
        cons.append(Bm.conj().T@Y@Bm + (1-on[L])*10*np.eye(2) >> 0)
    for j,v in enumerate(sp):
        vv=np.outer(v,v.conj())
        cons.append(cp.real(cp.trace(vv@Y)) + (1-on[12+j])*10 >= 0)
    prob=cp.Problem(cp.Minimize(cp.real(cp.trace(G@Y))),cons)
    def solve(E):
        on.value=np.array([1.0 if (E>>e)&1 else 0.0 for e in range(nE)])
        prob.solve(solver=cp.CLARABEL)
        return prob.value, Y.value
    def nonneg_set(Yv,tol=1e-7):
        m=0
        for L in range(12):
            if np.linalg.eigvalsh(Bs[L].conj().T@Yv@Bs[L]).min()>=-tol: m|=1<<L
        for j,v in enumerate(sp):
            if np.real(v.conj()@Yv@v)>=-tol: m|=1<<(12+j)
        return m
    feas=[]; infeas=[]; nsdp=0; amb=[]; mincert=[1e9]
    status={}
    order=sorted(closed,key=lambda T:-bin(T).count('1'))
    for T in order:
        E=Eof(T)
        if any((E&f)==f for f in feas): status[T]=1; continue
        if any((E&n)==E for n in infeas): status[T]=0; continue
        val,Yv=solve(E); nsdp+=1
        if val>-1e-6:
            status[T]=1; feas.append(E)
            if val<-1e-8: amb.append((T,val))
        else:
            # robust certificate: min eig over E's elements >= -eps with 3 eps < |val|
            eps=0.0
            for L in range(12):
                if (E>>L)&1: eps=max(eps,-np.linalg.eigvalsh(Bs[L].conj().T@Yv@Bs[L]).min())
            for j,v in enumerate(sp):
                if (E>>(12+j))&1: eps=max(eps,-np.real(v.conj()@Yv@v))
            valc=float(np.real(np.trace(Yv)))
            assert np.allclose(Yv,Yv.conj().T) and 3*eps < -valc, (val,valc,eps)
            mincert[0]=min(mincert[0],-valc-3*eps)
            status[T]=0; infeas.append(nonneg_set(Yv) | E)  # E certified; N(Y) with tol
            # (N(Y) tolerance 1e-7 << |val| ~ certification margin; recheck below)
    print('smallest certificate slack (-TrY - 3 eps):',mincert[0])
    print('SDPs solved:',nsdp,' feasible-minimal:',len(feas),' certificates:',len(infeas),' ambiguous:',len(amb),' time %.1fs'%(time.time()-t0))
    exc=[T for T in order if status[T]==1]
    # maximal excludable
    exc_sorted=sorted(exc,key=lambda T:-bin(T).count('1'))
    maxi=[]
    for T in exc_sorted:
        if not any((T&U)==T for U in maxi): maxi.append(T)
    Bmask=sum(1<<k for k in range(Wn) if wt[k]=='B'); Amask=((1<<Wn)-1)^Bmask
    from collections import Counter
    print('maximal excludable sets:',len(maxi),' (|T|,|T∩A|,|T∩B|) counts:',
          Counter((bin(T).count('1'),bin(T&Amask).count('1'),bin(T&Bmask).count('1')) for T in maxi))
    print('max |T∩B| over excludable sets:',max(bin(T&Bmask).count('1') for T in exc))
    # LP fractional cover
    A=np.array([[ (T>>k)&1 for T in maxi] for k in range(Wn)],dtype=float)
    res=linprog(np.ones(len(maxi)),A_ub=-A,b_ub=-np.ones(Wn),bounds=(0,None),method='highs')
    print('fractional cover LP value:',res.fun)
    dual=-res.ineqlin.marginals
    print('dual weights by type: A',sorted(set(np.round(dual[[k for k in range(Wn) if wt[k]=="A"]],6))),
          ' B',sorted(set(np.round(dual[[k for k in range(Wn) if wt[k]=="B"]],6))))
    # integer cover
    r2=milp(np.ones(len(maxi)),constraints=LinearConstraint(A,lb=np.ones(Wn),ub=np.inf),
            integrality=np.ones(len(maxi)),bounds=Bounds(0,1),options={'time_limit':300})
    sel=[j for j in range(len(maxi)) if r2.x[j]>0.5]
    print('integer cover:',r2.fun,r2.status,r2.message,' sizes',[bin(maxi[j]).count('1') for j in sel])
    json.dump({'nsdp':nsdp,'n_closed':len(closed),'maximal':[str(T) for T in maxi],
               'lp':res.fun,'dual':list(dual),'int':r2.fun,'int_sel':[str(maxi[j]) for j in sel],
               'feas_minimal_E':feas,'amb':[(str(a),b) for a,b in amb]},open('cover_result.json','w'))
if __name__=='__main__':
    main()
