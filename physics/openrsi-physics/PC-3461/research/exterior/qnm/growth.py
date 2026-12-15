"""Examine rotating gravitational modes with positive imaginary frequency."""
from charged import Rotation, Rotating, Grid, Background, np, HERE
import charged_check as ck
import time
import csv,sys

targets={3:6.91327811+.01334256j,4:9.08718649+.01826878j,5:11.21231425+.01392325j,
         6:13.30976001+.00791854j,7:15.38797796+.00377270j,8:17.45142885+.00159846j}

def mesh(n,k):
    z=[0,.002,.008,.025,.073,.15,.24,.48,.74,1]
    return Grid([x*(1-1j*k*max(0,1-x/.24)**2) for x in z],[n]*8+[n+4])

def compute(K=4,tau=.1,J=12,n=16,k=0.,degree=None,fix=0.,scale=4.,save=None):
    bg=Background(tau,degree=degree,scale=scale)
    p=Rotating(bg,mesh(n,k),K,range(K-2,J+1,2),trace_fix=fix)
    o,y=p.near(targets[K],k=1)
    m=p.mode(o[0],y[:,0])
    if save:
        np.savez_compressed(HERE/'modes'/(save+'.npz'),om=m.om,tau=tau,scale=scale,degree=degree or 0,
             points=p.grid.points,counts=p.grid.counts,degrees=m.degrees,values=m.values,K=K)
    return p,m

def summary(p,m):
    return dict(re=m.om.real,im=m.om.imag,offset=p.offset,**ck.inspect(m,nq=27),
                top=np.max(abs(m.values[:,[t[0]==max(p.degrees) for t in p.labels]])))

def read(path):
    with np.load(path) as f:
        bg=Background(float(f['tau']),degree=int(f['degree']) or None,scale=float(f['scale']))
        return Rotation(bg,Grid(f['points'],f['counts']),f['degrees'],complex(f['om']),f['values'],int(f['K']))


def batch(tau,extra,n,k,degree=None,fix=0.,scale=4.,save=None,targets=targets):
    for K in targets:
        J=K-2+extra
        options=dict(K=K,tau=tau,J=J,n=n,k=k,degree=degree,fix=fix,scale=scale)
        p,m=compute(**options,save=save+str(K) if save else None)
        yield dict(**options,**summary(p,m))


if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument('tau',type=float)
    a.add_argument('--extra',type=int,default=12)
    a.add_argument('--n',type=int,default=16)
    a.add_argument('--k',type=float,default=0.)
    a.add_argument('--degree',type=int)
    a.add_argument('--fix',type=float,default=0.)
    a.add_argument('--scale',type=float,default=4.)
    a.add_argument('--save')
    a.add_argument('--targets',nargs='+',type=int,default=list(targets))
    writer=None
    for row in batch(**vars(a.parse_args())):
        if writer is None:
            writer=csv.DictWriter(sys.stdout,fieldnames=row,lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()
