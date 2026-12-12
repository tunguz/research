"""Discover conic witnesses. Output is independently checked with interval and modular arithmetic."""
import argparse,gzip,itertools,json,os,time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import seed_geometry as sg
from seed_geometry import COEFF,S,columns,geometry,eligible,all_columns

def mid(v):return (v.lo+v.hi)/(2*S)
def vec(v):return np.array([mid(x)+1j*mid(y) for x,y in v])
def atom(v):
    m=np.outer(v,v.conj())/np.vdot(v,v).real
    return [*m.diagonal().real,*[x for i,j in itertools.combinations(range(3),2) for x in (m[i,j].real,m[i,j].imag)]]
def hmat(h):
    H=np.diag(h[:3].astype(complex))
    for k,(i,j) in enumerate(itertools.combinations(range(3),2)):
        H[i,j]=(h[3+2*k]+1j*h[4+2*k])/2;H[j,i]=H[i,j].conjugate()
    return H
def setup(seed):
    global A,Q,G,cost
    A=np.array([[mid(v) for v in c] for c in columns(seed)])
    Q=np.array([[vec(x) for x in pair] for pair in geometry(seed)[2]]).transpose(0,2,1)
    Q/=np.linalg.norm(Q,axis=1)[:,None,:]
    G=np.array([1,1,1,0,0,0,0,0,0])/3
    cost=np.random.default_rng(951).random((3,len(A)))
def discover(pair):
    a,b=pair;lines,planes=eligible(a,b);ix=all_columns(lines,planes);mat=A[ix]
    base=None
    for c in cost:
        lp=linprog(c[ix],A_eq=mat.T,b_eq=G,bounds=(0,None),method='highs')
        if not lp.success:break
        pos=np.flatnonzero(lp.x>1e-9)
        if len(pos)==9 and min(lp.x[pos])>1e-8 and np.linalg.cond(mat[pos])<1e8:return [a,b,'p',[ix[k] for k in pos]]
        base=[ix[k] for k in pos]
    if base is not None:return [a,b,'b',base]
    cuts=mat
    for _ in range(35):
        lp=linprog([0]*9+[1],A_ub=np.vstack((np.column_stack((-cuts,np.zeros(len(cuts)))),
            np.column_stack((np.eye(9),-np.ones(9))),np.column_stack((-np.eye(9),-np.ones(9))))),
            b_ub=np.r_[-np.ones(len(cuts))*.02,np.zeros(18)],A_eq=[[*G,0]],b_eq=[-1],bounds=[(None,None)]*10,method='highs')
        if not lp.success:break
        h=lp.x[:9]
        if max(abs(h))>1e7:break
        H=hmat(h);bad=[]
        for j in planes:
            ev,v=np.linalg.eigh(Q[j].conj().T@H@Q[j])
            if ev[0]<.001:bad.append(atom(Q[j]@v[:,0]))
        if not bad:return [a,b,'d',np.rint(h*1000000).astype('int64').tolist()]
        cuts=np.vstack((cuts,*bad))
    return [a,b,'?',[]]
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('seed',type=int,choices=(2,3,5));parser.add_argument('--workers',type=int,default=4);o=parser.parse_args()
    setup(o.seed)
    jobs=[p for p,orb in sg.orbits(o.seed)]
    with ProcessPoolExecutor(max_workers=o.workers,mp_context=get_context('fork')) as ex:
        rows=list(ex.map(discover,jobs,chunksize=50))
    print(o.seed,len(rows),Counter(r[2] for r in rows),flush=True)
    (Path(__file__).parent/f'seed-{o.seed}.json.gz').write_bytes(gzip.compress(json.dumps(rows,separators=(',',':')).encode(),mtime=0))
