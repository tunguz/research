"""Independent fixed-depth secondary-root search for the coupled matching system."""
from pathlib import Path
import sys
import csv
import argparse
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import numpy as np
from scipy import linalg
from balanced import Balanced
from experiment import continuation, refine
from deeper import extend
from numpy.polynomial.legendre import leggauss,legval


DEPTH={-6:7.2,4:6.75}
SUFFIX={-6:'m',4:'p'}


def load(tau):
    """Read three coarse states sorted by increasing clock."""
    with np.load(HERE/'hunt_roots.npz',allow_pickle=False) as f:
        y,a,w=(f[key+SUFFIX[tau]] for key in 'yaw')
    return list(zip(y,a,w))


def save(roots):
    arrays={}
    for tau,states in roots.items():
        for key,values in zip('yaw',zip(*states)):
            arrays[key+SUFFIX[tau]]=np.stack(values)
    np.savez_compressed(HERE/'hunt_roots.npz',**arrays)


def pack(p,data):
    y,a,w=data
    return np.r_[y[p.part][p.active],a,w]


def unpack(p,x):
    y=p.initial.astype(x.dtype)
    y[p.part][p.active]=x[:-2]
    p.correct(y,*x[-2:])
    return y,x[-2],x[-1]


def residual(p,x):
    y,_,_=unpack(p,x)
    r=p.operator(p.jet(y))[0].ravel()[p.index]
    return np.r_[r,p.constraints(y)]


def derivative(p,x):
    y,a,w=unpack(p,x)
    f=p.jet(y)
    r,I=p.operator(f)
    _,grad=p.constraints(y,True)
    J=np.empty((len(x),len(x)))
    J[:-2,:-2]=p.jac(f,I)
    J[-2:,:-2]=grad[:,p.index]
    for i in (-2,-1):
        t=x.astype(complex)
        t[i]+=1.e-24j
        J[:,i]=residual(p,t).imag*1.e24
    return J


def seeds(p,x):
    # Leading two right singular directions, via block inverse iteration.
    J=derivative(p,x)
    fact=linalg.lu_factor(J)
    def invert(rhs,tr=False):
        return linalg.lu_solve(fact,rhs,trans=int(tr))
    U=np.random.default_rng(1701).standard_normal((len(x),3))
    for _ in range(4):
        U=linalg.qr(invert(invert(U,True)),mode='economic')[0]
    V,S,T=linalg.svd(invert(U,True),full_matrices=False)
    u,v=np.einsum('ij,kj->ki',U,T[:2])
    r=residual(p,x)
    def quadratic(w):
        h=1.e-4
        b=(residual(p,x+h*w)+residual(p,x-h*w)-2*r)/(2*h*h)
        return invert(b)
    X,Z=quadratic(u),quadratic(v)
    Y=quadratic(u+v)-X-Z
    A,B,C=np.einsum('ij,j->i',np.stack([X,Y,Z]),u)
    D,E,F=np.einsum('ij,j->i',np.stack([X,Y,Z]),v)
    # Nonzero root of a*u+b*v+quadratic(a*u+b*v)=0 after projection
    # onto span(u,v), using t=b/a. Correct the perpendicular quadratic too.
    for t in np.roots([C,B-F,A-E,-D]):
        if t.imag: continue
        t=t.real
        k=-1/(A+B*t+C*t*t)
        y=k*(u+t*v)
        z=-k*k*(X+t*Y+t*t*Z)-y
        yield y,z


def anchor(tau):
    """Reach a known root by continuing the original grid at fixed power 3."""
    if tau==4:
        for _,data in continuation(tau):
            pass
        for d in (6.25,6.5,6.75):
            p=Balanced(tau,22,6,d)
            data=p.balance(data)
    elif tau==-6:
        p,data=next(extend(tau))  # D=7
        prior=None
        for j in range(1,9):
            p=Balanced(tau,22,6,7.+.025*j)
            guess=data if prior is None else tuple(2*cur-prev for cur,prev in zip(data,prior))
            prior,data=data,p.balance(guess)
    else:
        raise ValueError(tau)
    assert p.depth==DEPTH[tau]
    return p,data


def discover(tau):
    """Use the two-mode predictors to start full coupled Newton solves."""
    p,data=anchor(tau)
    x=pack(p,data)
    roots=[data]
    for tangent,normal in seeds(p,x):
        if abs(tangent).max()>1.:
            continue
        z=unpack(p,x+tangent+normal)
        state=p.balance(z,maxit=18)
        if all(abs(pack(p,state)-pack(p,old)).max()>1.e-5 for old in roots):
            roots.append(state)
    if len(roots)!=3:
        raise RuntimeError(('rerun did not recover three roots',tau,len(roots)))
    return sorted(roots,key=lambda v:v[1])


def projection(p,y,n):
    x,w=leggauss(n)
    _,_,k,l=p.gap(y,x)
    coeff=4.5*(w*k[:,1,1]*legval(x,[0,0,0,0,1])).sum()
    rms=np.sqrt(.5*(w*((k*k).sum(axis=(1,2))+l*l)).sum())
    return coeff,rms


def check(p,root,state,power):
    y,a,w=state
    p.factor,p.omega=np.exp(a),w
    # Stored boundary equations, active collocation rows and two scalar constraints.
    ref=p.initial.copy()
    p.correct(ref,a,w)
    np.testing.assert_allclose(y[0,~p.active[0]],ref[0,~p.active[0]],atol=1.e-12)
    np.testing.assert_allclose(y[-1],ref[-1],atol=1.e-12)
    err=max(abs(residual(p,pack(p,state))))
    assert err<2.e-7
    stats=p.stats(y)
    b4,rms=projection(p,y,48)
    b4b,rmsb=projection(p,y,32)
    assert max(abs(b4-b4b),abs(rms-rmsb))<1.e-8
    print('%+d %d  %d x %d  clock %.8g  b4 %.8g  jump %.8g  Ric %.2g'%(
        p.tau,root,p.n,p.m,p.factor,b4,stats['jump'],stats['ein']),flush=True)
    return dict(tau=p.tau,depth=p.depth,root=root,radial=p.n,angular=p.m,power=power,
                clock=p.factor,omega=w,b4=b4,rms=rms,collocation=err,**stats)


def run(rebuild=False,coarse=False):
    if rebuild:
        save({t:discover(t) for t in DEPTH})
    rows=[]
    for tau,d in DEPTH.items():
        final=[]
        for i,state in enumerate(load(tau)):
            p=Balanced(tau,22,6,d)
            rows.append(check(p,i,state,3))
            if coarse:
                continue
            for n,m,power in ((32,8,3),(44,10,3),(44,10,4),(52,12,4)):
                p,state=refine(p,state,n,m,power)
                rows.append(check(p,i,state,power))
            row=rows[-1]
            assert row['ein']<2.e-5 and row['xi']<1.e-6
            assert row['metric']<1.e-8 and row['drift']<1.e-6
            for test in rows[-3:-1]:
                for name in ('equator','jump','b4','rms'):
                    assert abs(row[name]-test[name])<2.e-5
            final.append(row)
        for i,r in enumerate(final):
            for q in final[:i]:
                assert abs(q['equator']-r['equator'])>.01
        if final:
            assert all(abs(r['b4'])>.18 for r in final)
    if not coarse:
        with (HERE/'hunt.csv').open('w',newline='') as f:
            writer=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
            writer.writeheader()
            writer.writerows([{k:format(v,'.13g') for k,v in r.items()} for r in rows])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Leave assertions enabled.')
    parser=argparse.ArgumentParser()
    parser.add_argument('--rebuild',action='store_true',help='regenerate coarse roots from the seed')
    parser.add_argument('--coarse',action='store_true',help='skip refinements')
    run(**vars(parser.parse_args()))
