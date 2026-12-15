"""Find a real-axis pole using LU determinant signs and recover the metric by matching."""
from axis import Axis,Grid,np,linalg,HERE
from scipy.optimize import brentq
from sweep import inspect
from filter_mode import report,orbit_signal
import csv,sys,time

seeds={0.:.00282020,.1:.00268247,-.1:.00295985,.25:.00248006}

def mesh(n,refine):
    z=([0.,.000065,.00018,.000475,.00125,.00325,.0085,.022,.057,.144,.33,.56,.79,1.] if refine
       else [0.,.000125,.00042,.00133,.00425,.013,.041,.116,.29,.53,.76,1.])
    return Grid(z,[n]*(len(z)-2)+[n+4])


def locate(p,target,width):
    # The absolute determinant includes a large and rapidly varying scale.
    # Divide by a positive log-linear interpolant through bracket end values.
    a,b=target-width,target+width
    sa,la=p.signs(a)
    sb,lb=p.signs(b)
    assert sa*sb==-1, (target,sa,sb)
    def fn(x):
        if x==a: return sa
        if x==b: return sb
        s,l=p.signs(x)
        return s*np.exp(l-la-(lb-la)*(x-a)/(b-a))
    return brentq(fn,a,b,xtol=1.e-13)


def reconstruct(p,sigma):
    W,blocks=p.signs(sigma,return_wall=True)
    # Scale the common interface values with the coframe adapted to the
    # throat, and scale the derivative row in the corresponding log radius.
    rows=[]
    cols=[]
    for i in p.grid.inter:
        z=float(p.z[i])
        r=z+sigma*.06
        a=np.array([1./(5*r),r,1.,1.,1.])
        u=np.array([a[m]*a[l] for _,_,(m,l) in p.labels])/p.factor
        rows.extend(r*u)
        cols.extend(1./u)
    L=W*np.array(rows)[:,None]*np.array(cols)
    _,s,V=linalg.svd(L,check_finite=False)
    w=V[-1]*np.array(cols)
    H=np.zeros((p.n,p.d))
    H[p.grid.inter]=w.reshape(-1,p.d)
    for slot,ix,Y in blocks:
        H[ix]=-np.einsum('ij,j->i',Y,w[slot]).reshape(-1,p.d)
    m=p.mode(1j*sigma,(H/p.factor).astype(complex))
    return m,s[-1],s[-2],s[0]


def calculate(tau,J,n,refine,degree,scale,amp,fix,save=False):
    deg=(2,) if tau==0 else tuple(range(0,J+1,2))
    p=Axis(tau,n,deg,mesh=mesh(n,refine),degree=degree,scale=scale,trace_fix=fix)
    p.balance(amp)
    p.prep()
    sigma=locate(p,seeds[tau],3.e-7)
    m,s0,s1,smax=reconstruct(p,sigma)
    if save:
        np.savez_compressed(HERE/f'axis_{tau}.npz',om=m.om,tau=tau,scale=scale,
                            degree=p.bg.degree,points=p.grid.points,counts=p.grid.counts,
                            degrees=deg,values=m.values)
    detail=inspect(m)
    mu=np.polynomial.legendre.leggauss(37)[0]
    ext=report(m,np.linspace(.08,.98,19),mu)
    return dict(tau=tau,J=max(deg),n=n,nz=p.n,d=p.d,refine=int(refine),degree=p.bg.degree,
                scale=scale,amp=amp,fix=fix,sigma=sigma,efold=1/sigma,s0=s0,s1=s1,smax=smax,
                **detail,Eext=ext['ein'],Lext=ext['lorenz'],ward37=ext['ward'],
                orbit37=orbit_signal(m,mu=mu),saved=int(save))


if __name__=='__main__':
    coarse='--coarse' in sys.argv
    writer=None
    for tau in seeds:
        r=(calculate(tau,10,15,False,20 if abs(tau)==.1 else None,3.6,15.,.5) if coarse
           else calculate(tau,14,18,True,None,4.,20.,0.,True))
        if writer is None:
            writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
            writer.writeheader()
        writer.writerow(r);sys.stdout.flush()
