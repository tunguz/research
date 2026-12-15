"""Increase angular order once the strongest radial amplification has passed."""
from copy import copy
from unittest.mock import patch
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import roots_legendre
from collocate import Angular,sh,axes
from metric import Exterior
from tilt_exterior import Tilted,complete
from shoot_wall import quotient
from shoot_check import circularity
from gram import einstein,normalized,spin_density


def extend(ex,radius=16.,degree=28,tol=2e-12):
    """Continue from radius using more harmonics, with zero added Cauchy data."""
    assert ex.start<radius<ex.end and ex.n<degree
    out=copy(ex)
    out.start=radius
    out.n=degree
    if isinstance(ex,Tilted):
        with patch.object(sh,'basis',complete):
            out.m=Angular(ex.key,degree)
    else:
        out.m=Angular(ex.tau,degree)
    l=np.log(radius/ex.a)
    X=ex.sol.sol(l).reshape(2,-1)
    def pad(a):
        return np.concatenate([np.pad(c,(0,b.shape[-1]-c.size))
                                for c,b in zip(np.split(a,ex.m.splits),out.m.b)])
    y0=np.concatenate([pad(v) for v in X])
    out.sol=solve_ivp(out.m.rhs,[l,np.log(out.end/out.a)],y0,method='DOP853',
                      dense_output=True,rtol=tol,atol=tol*.01)
    if not out.sol.success:
        raise RuntimeError(out.sol.message)
    # Route calls inside this cut through the original charts.
    outside=out.metric
    out.metric=lambda r,x: ex.metric(r,x) if r<radius else outside(r,x)
    return out


def check(ex,nq=54):
    x,w=roots_legendre(nq)
    tilted=isinstance(ex,Tilted)
    ref=ex.bg if tilted else axes._source()[ex.tau][1]
    left,right=ref['j_left'],ref['j_right']
    j0=np.array([left+right,(left-right)/2])
    for r in (.5,1.,2.,4.,8.,12.,16.,24.,32.,64.,96.,128.,192.,256.,384.,512.,768.,1024.,2048.,4096.):
        jets=ex.metric(r,x)
        G,H=quotient(*jets)
        R=max(np.max(abs(q)) for q in normalized(G[0],H[0],*einstein(*G,*H)))
        circ=circularity(jets,G,H)
        spin=np.einsum('i,ij->j',w,spin_density(*G[:2],H[0]))
        drift=np.max(abs(spin-j0))/j0[0]
        d=ex.source(r)
        m=ex.moments(r)
        yield dict(r=r,gram=R,curl=circ,spin=drift,Jpsi=spin[0],Jphi=spin[1],
                   min_dU=min(d['dU']),min_E=min(d['E']),min_F=min(d['F']),min_N=min(d['N']),
                   T=d['T'],omega=d['omega'],frame=d.get('tilt',0.),
                   **{k+str(j):m[k][j] for k in ['q','N','E','F','V'] for j in range(1,9)})


def run():
    import csv
    from pathlib import Path
    rows=[]
    for branch,t,n in [(0,.05,12),(0,.1,12),(1,.25,16),(1,.5,16),
                       (0,.05,10),(0,.05,13),(0,.1,10),(0,.1,13),
                       (0,.05,15)]:
        base=Tilted(t,n=n) if branch==0 else Exterior(t,n)
        wide=extend(base)
        rr=list(check(wide))
        for d in rr:
            rows.append(dict(branch=branch,tau=t,n=n,**d))
        print(branch,t,n,*['%.3g'%max(r[k] for r in rr if r['r']<=256) for k in ['gram','curl','spin']],
              *['%.9g'%rr[-1]['q'+str(j)] for j in range(2,7)],flush=True)
    with (Path(__file__).parent/'refined.csv').open('w') as f:
        out=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)

if __name__=='__main__': run()
