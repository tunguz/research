"""Discover F3 pair witnesses using SciPy/HiGHS. Replay uses verify_f3.py."""
import os
import gzip
import json
from pathlib import Path
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from f3_geometry import (S, geometry, columns, all_columns, eligible, orbits, COEFF, target)

POINT=os.environ.get("PC1816_POINT","F3")
if POINT not in ("F3","H0"):raise ValueError("unknown point")
OUT=Path(__file__).resolve().parent
def mid(x):return (x.lo+x.hi)/(2*S)
def zmid(z):return mid(z[0])+1j*mid(z[1])
def vec(v):return np.array([zmid(z) for z in v])
def col(v):
    m=np.outer(v,v.conj())/(np.vdot(v,v).real)
    return np.array([*np.diag(m).real,*[v for i,j in combinations(range(3),2) for v in (m[i,j].real,m[i,j].imag)]])
def hmat(h):
    m=np.diag(np.asarray(h[:3],dtype=complex))
    for (i,j),(a,b) in zip(combinations(range(3),2),np.array(h[3:]).reshape(3,2)):
        m[i,j]=(a+1j*b)/2
        m[j,i]=m[i,j].conjugate()
    return m

A=np.array([[mid(x) for x in row] for row in columns(POINT)])
Q=np.array([[vec(x) for x in pair] for pair in geometry(POINT)[3]]).transpose(0,2,1)
Q=Q/np.linalg.norm(Q,axis=1)[:,None,:]
I=np.array(target(POINT))/sum(target(POINT)[:3])
rng=np.random.default_rng(5920)
rand=rng.random((6,len(A)))

def discover(a,b):
    lines,planes=eligible(a,b,POINT)
    ix=all_columns(lines,planes)
    mat=A[ix]
    base=None
    for cost in rand:
        sol=linprog(cost[ix],A_eq=mat.T,b_eq=I,bounds=(0,None),method='highs')
        if not sol.success:break
        idx=np.flatnonzero(sol.x>1e-10)
        if len(idx)==9:
            vals=sol.x[idx]
            if np.min(vals)>1e-8 and np.linalg.cond(mat[idx])<1e8:
                return ['p',[ix[k] for k in idx]]
        base=[ix[k] for k in idx]
    if base is not None:
        return ['b',base]
    cuts=mat
    for _ in range(35):
        lp=linprog([0]*9+[1], A_ub=np.vstack((np.column_stack((-cuts,np.zeros(len(cuts)))),
                   np.column_stack((np.eye(9),-np.ones(9))),np.column_stack((-np.eye(9),-np.ones(9))))),
                   b_ub=np.r_[-np.ones(len(cuts))*.02,np.zeros(18)],
                   A_eq=[[*I,0]],b_eq=[-1],bounds=[(None,None)]*10,method='highs')
        if not lp.success:return ['?',[]]
        h=lp.x[:9]
        if max(abs(h))>1e7:return ['?',[]]
        H=hmat(h)
        bad=[]
        for j in planes:
            ev,v=np.linalg.eigh(Q[j].conj().T@H@Q[j])
            if ev[0]<.001:bad.append(col(Q[j]@v[:,0]))
        if not bad:return ['d',np.rint(h*1000000).astype('int64').tolist()]
        cuts=np.vstack([cuts,*bad])
    return ['?',[]]

def refine(a,b):
    lines,ps=eligible(a,b,POINT)
    ix=all_columns(lines,ps); mats=A[ix]
    co=np.array([(d,x,y) for d in (1,2,4,8,16) for x in range(-16,17) for y in range(-16,17)])
    co=co[np.gcd.reduce(np.abs(co),axis=1)==1]
    cof=np.stack((co[:,0],co[:,1]+1j*co[:,2]))
    new=[]
    for j in ps:
        vs=(Q[j]@cof).T
        new.append(np.array([col(v) for v in vs]))
    mats=np.vstack((mats,*new))
    for _ in range(8):
        lp=linprog(rng.random(len(mats)),A_eq=mats.T,b_eq=I,bounds=(0,None),method='highs')
        if not lp.success: print(a,b,'no',flush=True);return ['?',[]]
        pp=np.flatnonzero(lp.x>1e-9)
        if len(pp)!=9:continue
        supp=[ix[k] if k<len(ix) else [ps[(k-len(ix))//len(co)],*co[(k-len(ix))%len(co)].tolist()] for k in pp]
        print(a,b,'yes',min(lp.x[pp]),supp,flush=True);return ['p',supp]
    return ['?',[]]

def cone_dual(a,b):
    import cvxpy as cp
    lines,ps=eligible(a,b,POINT)
    h=cp.Variable(9)
    indices={ij:k for k,ij in enumerate(combinations(range(3),2))}
    def entry(i,j):
        if i==j:return h[i]
        k=indices[tuple(sorted((i,j)))]
        return (h[3+2*k]+(1j if i<j else -1j)*h[4+2*k])/2
    H=cp.hermitian_wrap(cp.bmat([[entry(i,j) for j in range(3)] for i in range(3)]))
    obj=cp.Problem(cp.Minimize(I@h),[A[lines]@h>=0,cp.norm(h,'inf')<=1]+[
        cp.hermitian_wrap(Q[j].conj().T@H@Q[j])>>0 for j in ps])
    obj.solve(solver='CLARABEL',tol_gap_abs=1e-11,tol_feas=1e-11)
    if obj.value is None or obj.value>=-1e-6:raise ValueError(f"unresolved pair {(a,b)}")
    hh=h.value.copy()
    hh[:3]-=obj.value/2
    return ['d',np.rint(hh*10000000).astype('int64').tolist()]

def adaptive(a,b):
    lines,planes=eligible(a,b,POINT)
    named=all_columns(lines,planes)
    mats=list(A[named])
    local=np.random.default_rng(729*a+b)
    for step in range(100):
        mat=np.array(mats)
        lp=linprog([*I],A_ub=-mat,b_ub=np.zeros(len(mat)),bounds=(-1,1),method="highs")
        if lp.fun>=-1e-10:
            for _ in range(4):
                c=linprog(local.random(len(mat)),A_eq=mat.T,b_eq=I,bounds=(0,None),method="highs")
                if c.success:
                    supp=np.flatnonzero(c.x>1e-9)
                    if len(supp)==9 or all(isinstance(named[j],int) for j in supp):
                        return ['p' if len(supp)==9 else 'b',[named[j] for j in supp]]
            break
        h=lp.x.copy()
        # Spend half of the separating gap to make every original sampled cut strict.
        h[:3]-=lp.fun/2
        H=hmat(h)
        bad=False
        for j in planes:
            eig,V=np.linalg.eigh(Q[j].conj().T@H@Q[j])
            if eig[0]<-lp.fun/32:
                bad=True
                v=V[:,0];den=8192
                if abs(v[0])<1e-8:
                    d,x,y=0,1,0
                else:
                    ratio=v[1]/v[0]
                    d=max(1,round(den/max(1,abs(ratio))))
                    x,y=round(d*ratio.real),round(d*ratio.imag)
                for da,db in ((0,0),(1,0),(-1,0),(0,1),(0,-1)):
                    if d==0 and not (x+da or y+db):continue
                    z=[j,d,x+da,y+db]
                    if z not in named:
                        named.append(z);mats.append(col(Q[j]@np.array([d,x+da+1j*(y+db)])))
        if not bad:
            return ['d',np.rint(h*10**12).astype('int64').tolist()]
    return ['?',[]]

def rescue(a,b):
    import cvxpy as cp
    lines,ps=eligible(a,b,POINT)
    lam=cp.Variable(len(lines),nonneg=True);Y=[cp.Variable((2,2),hermitian=True) for _ in ps]
    def npmat(c):
        return np.diag(c[:3].astype(complex))+sum((np.eye(3)[i,:,None]*np.eye(3)[j,None,:]*(c[3+2*k]+1j*c[4+2*k])+np.eye(3)[j,:,None]*np.eye(3)[i,None,:]*(c[3+2*k]-1j*c[4+2*k])) for k,(i,j) in enumerate(combinations(range(3),2)))
    expr=sum((x*npmat(A[j]) for x,j in zip(lam,lines)))+sum((Q[j]@y@Q[j].conj().T for j,y in zip(ps,Y)))
    delta=cp.Variable()
    prob=cp.Problem(cp.Maximize(delta),[cp.hermitian_wrap(expr)==npmat(I), lam>=delta]+[y>>delta*np.eye(2) for y in Y])
    prob.solve(solver='CLARABEL',tol_feas=2e-11,tol_gap_abs=2e-11,max_iter=1000)
    print(a,b,ps,'feasible?',prob.status,prob.value,flush=True)
    if lam.value is None:return
    named=all_columns(lines,ps)
    mat=list(A[named])
    for j,y in zip(ps,Y):
        ev,V=np.linalg.eigh(y.value)

        for u in V.T:
            if abs(u[0])<1e-10:continue
            z=u[1]/u[0]
            for den in (5,20,100,1000,10000,100000):
                d=max(1,round(den/max(1,abs(z))))
                for delta_a,delta_b in ((0,0),(-1,0),(1,0),(0,-1),(0,1)):
                    x=round(d*z.real)+delta_a;y1=round(d*z.imag)+delta_b
                    key=[j,d,x,y1]
                    if key not in named:
                        named.append(key);mat.append(col(Q[j]@np.array([d,x+1j*y1])))
    M=np.array(mat)
    for k in range(30):
        lp=linprog(rng.random(len(M)),A_eq=M.T,b_eq=I,bounds=(0,None),method='highs',options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if lp.success:
            ix=np.flatnonzero(lp.x>1e-10)
            if np.linalg.cond(M[ix])<1e9:
                print('SUCCESS',flush=True);return ['p' if len(ix)==9 else 'b',[named[i] for i in ix]]
    print('failed',flush=True)

if __name__=='__main__':
    from collections import Counter
    import time
    from concurrent.futures import ProcessPoolExecutor
    jobs=sorted(p for p,orb in orbits(POINT))
    out=[]; counts=Counter()
    def discover_pair(pair):return discover(*pair)
    # fork explicitly to avoid expensive re-import on macOS.
    from multiprocessing import get_context
    with ProcessPoolExecutor(max_workers=3,mp_context=get_context('fork')) as pool:
        for (a,b),(typ,data) in zip(jobs,pool.map(discover_pair,jobs,chunksize=20)):
            out.append([a,b,typ,data]);counts[typ]+=1
            if len(out)%500==0:print(len(out),counts,flush=True)
    unresolved=[r for r in out if r[2]=="?"]
    def adaptive_pair(r):return adaptive(*r[:2])
    with ProcessPoolExecutor(max_workers=3,mp_context=get_context('fork')) as pool:
        for r,val in zip(unresolved,pool.map(adaptive_pair,unresolved,chunksize=4)):
            r[2:]=val
    for r in out:
        if r[2]=="?":r[2:]=refine(*r[:2])
        if r[2]=="?":
            try:r[2:]=cone_dual(*r[:2])
            except ValueError:
                val=rescue(*r[:2])
                if val:r[2:]=val
    print('complete',len(jobs),Counter(r[2] for r in out),flush=True)
    (OUT/(POINT.lower()+'_pairs.json.gz')).write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
