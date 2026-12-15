"""Numerical estimate of the first free transverse rotation at the round end."""
from pathlib import Path
import csv
import sys
import numpy as np
from numpy.polynomial import chebyshev as ch
from numpy.polynomial.legendre import leggauss

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from hunt import DEPTH,load
from balanced import Balanced
from experiment import refine
from solve import sample
from gram import spin_density


def endpoint(p,y,u):
    # v is V/W0 with W0=Omega0+O(x^-2). At the edge v=0 by construction.
    vals=sample(p.z,p.u,p.z,u,y)[:,0,8].reshape(len(p.z),len(u))
    assert abs(vals[-1]).max()<1.e-12
    t=1+2*np.log(p.z)/p.depth
    coeff=ch.chebfit(t,vals,p.n)
    d1,d2=[ch.chebval(1.,ch.chebder(coeff,k,scl=2/p.depth)) for k in (1,2)]
    s=p.s
    om=np.sqrt((1+2*s)/(2*s))
    return -s*om*d1,.5*s*s*om*(d2-d1)


def extrapolate(p,y,u):
    # Read V directly from the Gram matrix. Independently use a normal
    # derivative from the two angular Komar currents. No endpoint nodes.
    r=np.linspace(.004,.07,15)
    z=1-p.s*r
    g,h=p.outside(y,z,u)
    G=g[0]
    H=G[:,1,2]/G[:,1,1]
    V=(G[:,0,2]-H*G[:,0,1])/(G[:,2,2]-H*G[:,1,2])
    flux=spin_density(G,g[1],h[0])
    J=flux[:,1]-H*flux[:,0]
    v=V.reshape(len(r),-1)/r[:,None]**2
    k=-4*J.reshape(len(r),-1)/(1-u**2)
    # Fit in inverse squared radius, not log z.
    return [np.polynomial.polynomial.polyfit(r,data,5)[0] for data in (v,k)]


def observe(p,state,i,power):
    y,a,w=state
    u,wt=leggauss(24)
    x=np.r_[.5,u]
    lin,quad=endpoint(p,y,x)
    v,j=extrapolate(p,y,x)
    rms=np.sqrt(.5*(wt*quad[1:]**2).sum())
    row=dict(tau=p.tau,depth=p.depth,root=i,n=p.n,m=p.m,power=power,
             linear_max=max(abs(lin)),V2_half=quad[0],gram_half=v[0],flux_half=j[0],
             V2_rms=rms,gram_diff=max(abs(quad-v)),flux_diff=max(abs(quad-j)))
    print('%+d %d %d'% (p.tau,i,p.n),' '.join('%.7g'%k for k in list(row.values())[6:]),flush=True)
    return row


def run():
    rows=[]
    for tau,d in DEPTH.items():
        for i,state in enumerate(load(tau)):
            p=Balanced(tau,22,6,d)
            for n,m,power in ((32,8,3),(44,10,4),(52,12,4)):
                p,state=refine(p,state,n,m,power)
                row=observe(p,state,i,power)
                if n==52:
                    assert abs(row['V2_half'])>4.e-3 and row['V2_rms']>5.e-3
                    assert row['linear_max']<1.e-9
                    assert max(row['gram_diff'],row['flux_diff'])<5.e-7
                    assert abs(rows[-1]['V2_half']-row['V2_half'])<5.e-7
                    assert abs(rows[-1]['V2_rms']-row['V2_rms'])<5.e-7
                rows.append(row)
    assert len(rows)==18
    with (HERE/'hunt_stress.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
