"""Continue the even, nonoscillatory mode at a common shift through Kerr."""
from pathlib import Path
import sys,json,csv
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'qnm_axis'))
from axis import Background,Multi
from modes import mesh
from compare import invariant
from sweep import inspect, read
import shoot
from tensor_wave import ricci
from filter_mode import unpack


class Intermediate(Background):
    def _load(self,degree,outer_trim):
        self._shoot=shoot
        folder=HERE/'branch'
        with np.load(folder/f'ext_{self.tau}.npz') as data:
            self.degree=int(data['n'])
            self._s=data['s']
            self._a=float(data['scale'])
            a=data['terms']
            self._taylor=np.vstack((np.zeros_like(a[0]),a))
            self._panels=data['p']
            self.clock=float(data['clock'])
            self.rotation=float(data['rotation'])
        self._data=next(iter(json.loads((folder/f'new_{self.tau}.json').read_text()).values()))
        self._limit=1/(1+self._a/1.e6)
        self._limit_jet=self._state(np.array([self._limit]))[:,0]


def solve(tau,n,J,fix,target,alternate=False):
    if alternate:
        assert tau==.25
        from check_large import background
        bg=background()
        bg.scale=4.
    elif tau==0 or abs(tau) in (.1,.25):
        bg=Background(tau,scale=4.)
    else:
        bg=Intermediate(tau,scale=4.)
    g=mesh(n,False)
    g.z=g.z.real
    p=Multi(bg,g,tuple(range(0,J+1,2)),trace_fix=fix)
    f=np.array([20.,.0125,1.,1.,1.])
    scaling=np.array([f[i]*f[j] for _,_,(i,j) in p.labels])
    p.ops=[a*scaling[None,:,None]/scaling[None,None,:] for a in p.ops]
    o,v=p.near(1j*target,k=1,tol=1.e-12)
    m=p.mode(o[0],v[:,0].reshape(p.n,-1)/scaling)
    err=inspect(m)
    x,w=np.polynomial.legendre.leggauss(38)
    z=np.array([0.,.0001,.001,.01,.1,.3,.5,.8])
    H=invariant(m,z,x)
    ref=read(HERE.parent/'qnm_axis'/'axis_0.0.npz')
    U=invariant(ref,z,x)
    overlap=abs(np.einsum('ij,j->i',H.conj()*U,w))/np.sqrt(
             np.einsum('ij,j->i',abs(H)**2,w)*np.einsum('ij,j->i',abs(U)**2,w))
    r=np.linspace(0.,.984,51)
    E=ricci(*unpack(bg.jet(r,x))).reshape(len(r),len(x),5,5)
    return dict(tau=tau,n=n,J=J,fix=fix,target=target,sigma=m.om.imag,re=m.om.real,
                bg_error=np.max(abs(E)*(1-r[:,None,None,None])**2),
                horizon_overlap=overlap[0],min_overlap=min(overlap),**err)


if __name__=='__main__':
    fine='--fine' in sys.argv
    writer=None
    alternate='--alternate' in sys.argv
    for t in ([.25] if alternate else [-.10,-.05,-.01,0.,.01,.05,.1,.15,.2,.25]):
        r=solve(t,17,12,0.,.0027,alternate) if fine else solve(t,14,8,.3,.0029,alternate)
        if writer is None:
            writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
            writer.writeheader()
        writer.writerow(r)
        sys.stdout.flush()
