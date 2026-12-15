"""Numerical n=0 exteriors as radial-polynomial and angular-harmonic amplitudes."""
import csv
from pathlib import Path
import numpy as np
from numpy.polynomial.chebyshev import chebder,chebval
from scipy.fft import dct
from scipy.special import roots_legendre
from tilt_exterior import Tilted,prepare0,complete,quotient,HERE
from refined import extend,circularity,einstein,normalized,spin_density


def panels(ex,i0,i1,degree=15):
    """Pi-scaled Gauss nodes on each factor-of-two interval in affine radius."""
    coords=np.cos(np.pi*(np.arange(degree+1)+.5)/(degree+1))
    def project(k):
        ls=np.log(2)*(k+.5+.5*coords)-np.log(ex.a)
        vals=ex.sol.sol(ls).reshape(2,-1,degree+1)[0]
        coeff=dct(vals,axis=1,type=2).T/(degree+1)
        coeff[0]*=.5
        return coeff
    return np.stack([project(k) for k in range(i0,i1)])


def save(tau):
    base=Tilted(tau,n=13)
    wide=extend(base)
    inner=np.stack([np.concatenate(c) for c in base.coeff])
    path=HERE/('tilted_'+str(tau)+'.npz')
    np.savez_compressed(path,tau=tau,tilt=base.tilt,a=base.a,inner=inner,
                        lower=panels(base,0,4),upper=panels(wide,4,12))
    return path


class Archive(Tilted):
    """Metric jets differentiated from the saved field, without making an ODE call."""
    def __init__(self,path):
        with np.load(path,allow_pickle=False) as f:
            self.tau,self.tilt,self.a=map(float,(f['tau'],f['tilt'],f['a']))
            self.n0,self.start,self.end=20,1.,4096.
            sizes=[b.shape[-1] for b in complete(np.zeros(1),self.n0)]
            self.coeff=[np.split(v,np.cumsum(sizes)[:-1]) for v in f['inner']]
            self.N=len(self.coeff)
            self.lower,self.upper=f['lower'],f['upper']
        self.key,self.bg=prepare0(self.tau,self.tilt)

    def archived(self,r):
        l=np.log2(r)
        k=min(11,np.frexp(r)[1]-1)
        p=(self.upper[k-4] if k>=4 else self.lower[k])
        return [chebval(2*(l-k)-1,chebder(p,j,scl=2/np.log(2))) for j in range(3)]

    def metric(self,rho,x,raw=False):
        if not 0<rho<=self.end:
            raise ValueError('affine radius outside saved exterior')
        self.n=13 if rho<16 else 28
        return super().metric(rho,x,raw)


def validate(ex):
    x,w=roots_legendre(58)
    j0=ex.bg['j_left']+ex.bg['j_right']
    j1=(ex.bg['j_left']-ex.bg['j_right'])/2
    grid=np.exp2(np.arange(-2,12,1/6)+.073)
    for r in np.r_[grid,4096.]:
        jets=ex.metric(r,x)
        G,H=quotient(*jets)
        err=max(np.max(abs(b)) for b in normalized(G[0],H[0],*einstein(*G,*H)))
        spin=np.einsum('i,ij->j',w,spin_density(*G[:2],H[0]))
        u=ex.source(r)
        q=ex.moments(r)['q']
        yield dict(tau=ex.tau,r=r,gram=err,curl=circularity(jets,G,H),
                   spin_err=np.max(abs(spin-[j0,j1]))/j0,min_dU=min(u['dU']),
                   min_N=min(u['N']),min_E=min(u['E']),min_F=min(u['F']),
                   q2=q[2],q3=q[3],q4=q[4],q6=q[6])


def jump(ex,r):
    x,_=roots_legendre(58)
    left=ex.metric(np.nextafter(r,0),x,True)
    right=ex.metric(r,x,True)
    return [np.max(abs(a-b)) for a,b in zip(left,right)]


def run():
    rows=[]
    for tau in (.05,.1):
        ex=Archive(save(tau))
        block=list(validate(ex))
        rows.extend(block)
        print(tau,block[-1],flush=True)
        print('through 256',*[max(r[k] for r in block if r['r']<=256)
                               for k in ['gram','curl','spin_err']])
        for r in [1.,16.]:
            print('join',r,jump(ex,r))
    with (HERE/'tilt_archive.csv').open('w') as f:
        out=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)


if __name__=='__main__':
    run()
