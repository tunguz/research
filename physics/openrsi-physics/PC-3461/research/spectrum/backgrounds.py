"""Smooth AdS near-horizon profiles on [-1,1], Λ=-1 and c=1.

Generate with python3 -B backgrounds.py. Only numpy is needed to load a
saved profile. 'B' is Q/(1-x^2) with simple zeros analytically divided out.
'm' and 'z' refer to the extremal Kerr comparison at matched spins.
"""
from pathlib import Path
from functools import lru_cache
import json
import sys
import numpy as np
from numpy.polynomial import Chebyshev as C

HERE=Path(__file__).resolve().parent
CASES = [
    ('n0_0',0,'0','0'), ('n1_0',1,'0','0'),
    ('n0_1',0,'1','0'), ('n0_0.5',0,'.5','0'), ('n0_2',0,'2','0'),
    ('n0_0.25',0,'.25','0'), ('n1_-0.6',1,'-.6','0'), ('n1_0.6',1,'.6','0'),
    ('n0_0.0001',0,'1e-4','0'), ('n0_0.01',0,'.01','0'),
    ('n0_0.1',0,'.1','0'), ('n0_1.5',0,'1.5','0'),
    ('n0_-1',0,'-1','0'), ('n0_1_a0.01',0,'1','.01'),
    ('n0_1_a0.03',0,'1','.03'), ('n1_-0.1',1,'-.1','0'),
    ('n1_0.1',1,'.1','0'), ('n1_1.37258',1,'1.372583029644867','0'),
    ('n0_0.5_a0.03',0,'.5','.03'), ('n0_1_a-0.03',0,'1','-.03')]


def kerr(m,z=0.):
    assert 0<=abs(z)<m and 3*m+abs(z)<1
    G=C([m,z])
    B=C([1-3*m,-z])
    K=8*m*(m*m-z*z)*(1-2*m)*((1-m)**2-z*z)
    P=C([2*m*(1-m)])
    if z:
        # Use an analytic reciprocal expansion to avoid roundoff in derivatives.
        root=np.sqrt(m*m-z*z)
        ratio=-z/(m+root)
        count=max(4, int(np.ceil(np.log(1.e-24*root)/np.log(abs(ratio))))) if ratio else 4
        coeff=2/root*ratio**np.arange(count)
        coeff[0]*=.5
        P=G+(1-2*m)*(m*m-z*z)*C(coeff).trim(1.e-22)
    return dict(G=G,Q=B*C([.5,0,-.5]),P=P,B=B,K=K,m=m,z=z)


def load(name,path=HERE/'profiles.json'):
    row=json.loads(Path(path).read_text())[name]
    return {k:C(v) if k in ('G','Q','P','B') else v for k,v in row.items()}


@lru_cache(maxsize=2)
def setup(N):
    if N < 8 or N % 2:
        raise ValueError('Use even polynomial degree N >= 8 for a central node.')
    sys.path.insert(0,str(HERE.parent))
    from physics import Solver,chebyshev_integrals,mp
    mp.mp.dps=80
    return Solver(N),chebyshev_integrals(N)[0]


def generate(task):
    name,n,tau,alpha,N=task
    s,T=setup(N)
    from physics import mp,even_constraints,kerr as kj,quadrature,endpoint
    if n not in (0,1) or (n and mp.mpf(alpha)):
        raise ValueError('Supports n=0, or n=1 with zero central slope.')
    x,i=s.x,s.mid
    t=mp.mpf(tau)
    slope=t*mp.mpf(alpha)
    m0=mp.mpf(7)/26 if n else mp.mpf(3)/14
    def cons(G):
        u,v=s.D1[i,:],s.D3[i,:].copy()
        v[i]-=t
        return np.array([u.dot(G)-slope,v.dot(G)],dtype=object),np.vstack([u,v])
    if n:
        cond=even_constraints(s,t)
        guess=m0*(1+t*x**4/24)
    else:
        cond=cons
        guess=m0+t*x**3/28+slope*x
    if t:
        G,res=s.solve(guess,cond,maxit=12,tol=mp.mpf('1e-50'))
    else:
        G,res=guess,mp.mpf(0)
    f=s.diagnostics(G)
    P,Q,K,Qp=f['P'],f['Q'],f['K'][i],f['Q1']
    assert min(G)>0 and min(P)>0 and min(Q[1:-1])>0 and Qp[0]<0<Qp[-1] and K>0
    if t:
        # At order one the central zero is prescribed by reflection symmetry.
        samples=np.delete(f['G3'],i) if n else f['G3']
        assert n==sum(a*b<0 for a,b in zip(samples,samples[1:]))
    B=Q.copy()
    B[0],B[-1]=-Qp[0]/2,Qp[-1]/2
    B[1:-1]/=1-x[1:-1]**2
    aq,jl,jr=quadrature(G,P,Qp,K)
    end=endpoint(G[-1],G[0],P[-1],P[0],Qp[-1],-Qp[0],K)
    def residual(m,z):
        _,l,r=kj(m,z)
        return l-jl,r-jr
    m,z=mp.findroot(residual,(m0,slope+(0 if n else 3*t/140)))
    def series(y):
        a=T.dot(y)
        return [float(u) if abs(u)>mp.mpf('1e-48') else 0. for u in a]
    record=dict(G=series(G),P=series(P),B=series(B),Q=series(Q),K=float(K),
                n=n,tau=float(t),slope=float(slope),m=float(m),z=float(z),N=N,
                area=float(aq),j_left=float(jl),j_right=float(jr),
                E=float(max(abs(v) for v in f['E'])),
                K_drift=float(max(abs(v-K) for v in f['K'])),
                charge_diff=float(max(abs(u/v-1) for u,v in zip((aq,jl,jr),end))),
                ODE_error=float(res))
    return name,record


def save(data,path):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,sort_keys=True,indent=1,allow_nan=False)+'\n')
    tmp.replace(path)


if __name__=='__main__':
    import argparse
    from multiprocessing import Pool
    ap=argparse.ArgumentParser()
    ap.add_argument('--degree',type=int,default=48)
    ap.add_argument('--jobs',type=int,default=4)
    ap.add_argument('--out',type=Path,default=HERE/'profiles.json')
    args=ap.parse_args()
    data={}
    with Pool(args.jobs) as pool:
        for name,record in pool.imap_unordered(generate,[(*r,args.degree) for r in CASES]):
            print(name,record['E'],record['K_drift'],flush=True)
            data[name]=record
    save(data,args.out)
