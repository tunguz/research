"""Test imposing the calculated quadratic q(U) literally at finite tau.

Keep the other boundary fields at their inferred nonlinear values.
"""
import numpy as np
from scipy.special import eval_legendre
from refine import load_solution
from drive import sample, reference, HERE
from validate_finite import invariant, surface, write


def target(t,U):
    a,b,c,d=(eval_legendre(j,U) for j in [2,4,6,8])
    return (.17308047640318463*t*b+t*t*(.025040310502096914*a
             +.006828401945540141*b-.06775428904163508*c-.04808433903091481*d))


def test(name):
    p,y,c=load_solution(name+'.npz')
    g,w,T,Omega,alias=invariant(p,y,c)
    wanted=target(p.tau,g['U'])
    diff=abs(wanted-g['q']).max()
    Om=np.sqrt((1+2*p.s)/(2*p.s))
    b,_=surface(p,y,c,p.u)
    v=y.copy()
    # Only W changes. Include the change in the rotating frame subtraction.
    v[-1,:,7]+=(T*target(p.tau,b['U'])+Omega-b['q'])/Om
    p.initial=p.inner_ref+p.rf*v[-1]
    p.ref=reference(p.s,p.zz,p.uu,p.jet(p.initial))
    v=p.solve(v,tol=8.e-9)
    G,_,_,_,_=invariant(p,v,c)
    actual=abs(G['q']-wanted).max()
    for key in ['E','F','N','V','U']:
        assert np.max(abs(g[key]-G[key]))<1e-12
    out=p.stats(v)
    return dict(file=name,tau=p.tau,max_change=diff,source_interpolation=actual,
                jump=out['jump'],ein=out['ein'],xi=out['xi'],dJ=out['dJ'])


if __name__=='__main__':
    rows=[]
    for name in ['fine10','fine25','fine50']:
        rows.append(test(name))
        print(rows[-1],flush=True)
    write('prescribed.csv',rows)
