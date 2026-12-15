"""Nonlinear grid and curve comparisons. These are numerical diagnostics."""
import csv
from functools import lru_cache
import sys
import warnings
import numpy as np
from scipy.optimize import brentq,root
from integral import HERE,solve,resonance
from fourier import spectrum

if sys.platform == 'darwin':
    # Some Accelerate builds report spurious flags after dense BLAS calls.
    warnings.filterwarnings("ignore",message=".* encountered in matmul",category=RuntimeWarning)


def save(name,rows):
    with (HERE/name).open('w') as f:
        out = csv.DictWriter(f,rows[0],lineterminator='\n')
        out.writeheader()
        out.writerows(rows)


def modes(bg,d):
    values,kappa,skew = spectrum(bg,0,0,d)
    assert np.all(np.isfinite(values)) and kappa==0 and skew<1e-8
    assert values[0]<-.2 and abs(values[1])<.12 and values[2]>.3
    return values[:3]


@lru_cache(maxsize=100)
def point(t,a,N=48,d=32):
    bg,k = solve(t,a,N)
    f,g = modes(bg,d),modes(k,d)
    return dict(tau=t,a=a,K=bg['K'],left=bg['j_left'],right=bg['j_right'],
                m=k['m'],z=k['z'],area_ratio_minus_one=bg['area']/k['area']-1,
                new1=f[0],new2=f[1],new3=f[2],kerr1=g[0],kerr2=g[1],kerr3=g[2])


def bracket(f,X,y):
    edges = [j for j in range(len(X)-1) if y[j]*y[j+1]<0]
    assert len(edges)==1
    j = edges[0]
    return brentq(f,X[j],X[j+1],xtol=2e-13)


def row(t,N=48,d=32):
    X = np.arange(-2,15)/400
    grid = [point(t,a,N,d) for a in X]
    def boundary(field,offset=0):
        y = [v[field]+offset for v in grid]
        return bracket(lambda a:point(t,a,N,d)[field]+offset,X,y)
    an = boundary('new2')
    ak = boundary('kerr2')
    bf = boundary('new1',.25) if grid[-1]['new1']<-.25 else ''
    def area(a):
        bg,k = solve(t,a,N)
        return bg['area']/k['area']-1
    aa = brentq(area,.01,.025,xtol=1e-12)
    fold = brentq(lambda a:solve(t,a,N,True),.02,.035,xtol=1e-14)
    res = brentq(lambda a:resonance(solve(t,a,N)[1],N),0,.01,xtol=1e-14)
    assert ak<aa<an and max(abs(fold-an),abs(res-ak))<5e-10
    assert all((v['new2']>0)==(v['a']>an) and (v['kerr2']>0)==(v['a']<ak)
               and (v['area_ratio_minus_one']>0)==(v['a']<aa) for v in grid)
    return grid,dict(tau=t,kerr_zero=ak,equal_area=aa,new_zero=an,spin_fold=fold,
                     kerr_resonance=res,new1_at_new_zero=point(t,an,N,d)['new1'],
                     new1_at_minus_quarter=bf)


def intersection(N=48,d=32):
    def fun(v):
        bg,k = solve(*v,N)
        e = modes(bg,d)
        return np.array([e[0]+.25,e[1]])
    sol = root(fun,[2.42,.02913],tol=1e-11)
    assert np.max(abs(sol.fun))<2e-12
    return point(*sol.x,N,d)


def partner(t,a,N=48,d=32):
    p = point(t,a,N,d)
    def residual(pair):
        bg,k = solve(*pair,N)
        return [np.log(bg['j_left']/p['left']),np.log(bg['j_right']/p['right'])]
    ratio = (a-181543/31302180)/(213076/7825545)
    guess = [t*ratio,(a+3/140)/ratio-3/140]
    sol = root(residual,guess,tol=2e-11)
    assert abs(sol.x[0]-t)>.03 and np.max(abs(sol.fun))<1e-11
    other = point(*sol.x,N,d)
    assert abs(other['kerr2']-p['kerr2'])<5e-11
    return dict(tau=t,a=a,partner_tau=sol.x[0],partner_a=sol.x[1],
                left=p['left'],right=p['right'],max_relative_error=max(abs(sol.fun)),
                new2=p['new2'],kerr2=p['kerr2'],partner2=other['new2'],
                new_area_change=p['area_ratio_minus_one'],
                partner_area_change=other['area_ratio_minus_one'])


if __name__=='__main__':
    pairs = [partner(1,a) for a in [0,.015,.025,.04,.05,.06]]
    save('partners.csv',pairs)
    print('Matched pairs computed',flush=True)
    cuts = [(40,24),(48,32),(64,40)]
    joint = [dict(N=N,degree=d,**intersection(N,d)) for N,d in cuts]
    save('intersection.csv',joint)
    grid,curves = [],[]
    for t in np.arange(1,25)/8:
        samples,curve = row(t)
        grid += samples
        curves.append(curve)
        print(t,curve['kerr_zero'],curve['equal_area'],curve['new_zero'],flush=True)
    save('grid.csv',grid)
    save('curves.csv',curves)
