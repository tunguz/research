"""Reproduce the nonlinear two-ended experiment, tables and stored node values."""
from pathlib import Path
import csv
import time
import numpy as np
from balanced import Balanced
from solve import sample

HERE=Path(__file__).resolve().parent
CUTS=(3,4,5,6)
GRIDS=((22,6),(32,8),(44,10),(52,12))


def refine(prob,data,n,m,power=4,N=12):
    y,a,w=data
    new=Balanced(prob.tau,n,m,prob.depth,ref_power=power,N=N)
    coords=sample(prob.z,prob.u,new.z,new.u,y)[:,0,:].reshape(new.initial.shape)
    return new,new.balance((coords,a,w),maxit=12)


def record(p,data,power):
    y,a,w=data
    r=p.operator(p.jet(y))[0]
    if not (np.isfinite(y).all() and abs(r).max()<1.e-7):
        raise ArithmeticError('Newton residual')
    summary=p.stats(y)
    row=dict(tau=p.tau,depth=p.depth,z_cut=p.z[0],radial=p.n,angular=p.m,
             power=power,terms=p.N,clock=np.exp(a),omega_relative=w,
             collocation=abs(r).max(),**summary)
    assert all(np.isfinite(v) for v in row.values())
    assert abs(summary['dJ'])<1.e-8
    print(p.tau,p.depth,p.n,p.m,power,p.N,
          'Ric %.3g  metric %.3g  max jump %.7g  equator %.7g' %
          (row['ein'],row['metric'],row['jump'],row['equator']),flush=True)
    return row


def angular_table(p,y):
    mu=np.linspace(0,.99,100)
    _,_,k,l=p.gap(y,mu)
    return [dict(tau=p.tau,depth=p.depth,mu=u,Ktt=v[0,0],Ktpsi=v[0,1],
                 Ktphi=v[0,2],Kpsipsi=v[1,1],Kpsiphi=v[1,2],
                 Kphiphi=v[2,2],Kmeridian=a) for u,v,a in zip(mu,k,l)]


def continuation(tau):
    old=None
    for a in np.arange(3,6.01,.25):
        p=Balanced(tau,*GRIDS[0],a)
        if old is None:
            old=(p.solve(tol=1.e-7,maxit=24),0.,0.)
        old=p.balance(old,maxit=12)
        if a in CUTS:
            yield p,old


def write(filename,rows):
    with (HERE/filename).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n')
        w.writeheader()
        w.writerows([{k:format(v,'.13g') for k,v in r.items()} for r in rows])


def run():
    start=time.perf_counter()
    rows=[]
    curves=[]
    for d in (3,6):
        kerr=Balanced(0,32,8,d,ref_power=4)
        # The unperturbed metric is known analytically in this gauge.
        kdata=(np.zeros_like(kerr.initial),0.,0.)
        rows.append(record(kerr,kdata,4))
        assert rows[-1]['jump']<1.e-8 and rows[-1]['ein']<1.e-7
    for tau in (-6,4):
        for p,data in continuation(tau):
            rows.append(record(p,data,3))
            p,data=refine(p,data,*GRIDS[1],power=3)
            rows.append(record(p,data,3))
            p,data=refine(p,data,*GRIDS[2],power=3)
            rows.append(record(p,data,3))
            if p.depth==6:
                alt,b=refine(p,data,*GRIDS[2],power=4,N=8)
                rows.append(record(alt,b,4))
            p,data=refine(p,data,*GRIDS[2],power=4)
            rows.append(record(p,data,4))
            p,data=refine(p,data,*GRIDS[3],power=4)
            row=record(p,data,4)
            rows.append(row)
            assert row['ein']<1.e-4 and row['metric']<1.e-8 and row['drift']<1.e-6
            assert abs(row['jump']-rows[-2]['jump'])<.0001
            curves.extend(angular_table(p,data[0]))
            if p.depth==6:
                tag='minus6' if tau==-6 else 'plus4'
                np.savez_compressed(HERE/('outer_'+tag+'.npz'),tau=tau,depth=p.depth,
                                    z=p.z,mu=p.u,fields=data[0],log_clock=data[1],
                                    omega_relative=data[2],power=4,terms=p.N)
    write('matching.csv',rows)
    write('junction.csv',curves)
    print('PASS  completed both truncated matching studies in %.1f s' %
          (time.perf_counter()-start))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
