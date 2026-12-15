"""Rectangular all-equations Kerr test in a different radial coordinate."""
from pathlib import Path
import sys
import numpy as np
import numpy.polynomial.chebyshev as cheb
from scipy import linalg, optimize
import csv
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/f) for f in ('qnm_ingoing','qnm_alternate','qnm')]
import gnc
from gnc import _mul, _inverse, _coord, _constant
from filter_mode import lin_einstein, unpack
from pencil import basis, unpack as sym, iperm

i,j=np.triu_indices(5)

class Kerr:
    """x=s/(1-u)^2, v normalized at infinity, angles corotating."""
    def __init__(self,s=1.4):
        self.s=s
        self.clock=1.
        self.rotation=np.sqrt(1+.5/s)

    def jet(self,u,mu,compact=False):
        u,mu=map(np.atleast_1d,(u,mu))
        s=self.s
        b=1+2*s
        w=1-u
        h=1+b*w**4
        # Coefficients of w²g in the ingoing chart, with derivatives in u.
        B=s*np.stack([h,-4*b*w**3,12*b*w*w])
        T=s*self.rotation*np.stack([1-w**4,4*w**3,-12*w*w])
        U=np.sqrt(s/h)*np.stack([np.ones_like(w),2*b*w**3/h,12*b*b*w**6/h**2-6*b*w*w/h])
        F=0.5*np.stack([(1-w*w)**2,4*w*(1-w*w),12*w*w-4])
        P=_coord(mu)
        I=_constant(np.ones_like(mu))
        Q=I-_mul(P,P)
        X=_constant(s*np.ones_like(w))
        out=np.zeros((3,3,len(u),len(mu),5,5),dtype=np.result_type(u,float))
        for a,c,R,M in [(0,0,F,I),(0,1,U,I),(0,3,T,I),(0,4,T,P/2),(2,2,X,_inverse(Q)/4),
                         (3,3,B,I),(3,4,B,P/2),(4,4,X,Q/4),(4,4,B,_mul(P,P)/4)]:
            out[...,a,c]+=np.einsum('au,bv->abuv',R,M)
            if a!=c:
                out[...,c,a]=out[...,a,c]
        return gnc._pack(out,u,compact)


def local_rows(bg,u,mu,scale,jj=2):
    """Matrix mapping the three radial derivative slots to 21 physical rows."""
    x=np.array([mu])
    Y=basis(x,(jj,))[:,0,sym,:][:,iperm][:,:,iperm]
    n=len(u)
    H=np.zeros((n,3,5,5,15))
    H[:,0]=Y[0]
    D=np.zeros((n,3,5,5,5,15))
    D[:,0,2]=Y[1]
    D[:,1,1]=Y[0]
    DD=np.zeros((n,3,5,5,5,5,15))
    DD[:,0,2,2]=Y[2]
    DD[:,1,1,2]=DD[:,1,2,1]=Y[1]
    DD[:,2,1,1]=Y[0]
    jets=tuple(np.moveaxis(a,-1,1).reshape((n*45,)+(5,)*(k+2)) for k,a in enumerate([H,D,DD]))
    g=tuple(np.repeat(a[:,0],45,axis=0) for a in bg.jet(u,x))
    w=1-u
    amp=np.array([1/(3*scale),scale,1.,1.,1.])
    out=np.concatenate([amp[i]*amp[j],amp,[1.]])
    row=(w[:,None]**(-np.repeat([2,3,4],[15,5,1])))*out[None,:]
    def rows(sigma):
        E,L,tr=lin_einstein(g,unpack(jets,sigma))
        return (np.column_stack((E[:,i,j],L,tr)).reshape(n,15,3,21)
                .transpose(0,3,2,1)*row[:,:,None,None])
    a=rows(0.)
    b,c=rows(.004),rows(-.004)
    return np.stack([a,(b-c)*.5,(b+c)*.5-a])


def factors(b):
    amp=np.array([1/(3*b),b,1.,1.,1.])
    # basis columns 0:6 scalars, base trace, then three pairs, then two shears
    a,t=np.triu_indices(3)
    return np.r_[amp[a]*amp[t],1.,np.repeat(amp[:3],2),1.,1.]


def cell(bg,l,r,n,mu,jj):
    length=r-l
    t=-np.cos(np.pi*np.arange(n+1)/(n+1))
    u=l+length*(1+t)/2
    amp=.5*(l+r)
    # Interior basis vanishes together with its first derivative at each end.
    D=[]
    for k in range(3):
        v=cheb.chebvander(t,n-1-k)
        D.append(np.einsum('ik,kj->ij',v,cheb.chebder(np.eye(n),k,scl=2/length,axis=0)))
    # Change coordinates: free higher Chebyshev terms and endpoint data.
    val=cheb.chebvander(np.array([-1.,1.]),n-1)
    der=np.einsum('ik,kj->ij',cheb.chebvander(np.array([-1.,1.]),n-2),cheb.chebder(np.eye(n),scl=2,axis=0))
    P=np.vstack((np.eye(n)[4:],val[0],der[0],val[1],der[1]))
    iv=linalg.inv(P)
    R,S,T=[np.einsum('ik,kj->ij',d,iv) for d in D]
    w=(1-u)[:,None]
    A=np.stack([w*w*R,w*w*S-2*w*R,w*w*T-4*w*S+2*R],axis=1)
    O=local_rows(bg,u,mu,amp,jj)
    ops=np.einsum('fnakb,nki->fnaib',O,A).reshape(3,len(u)*21,n,15)
    ops[:,:,:-4]/=factors(amp)
    for h,b in ((-4,max(l,r/4)),(-2,r)):
        ops[:,:,h]/=factors(b)
        ops[:,:,h+1]*=(length/b)/factors(b)
    return ops.reshape(3,len(u)*21,-1)


def qr(A):
    a=linalg.qr(A,mode='r',overwrite_a=True,check_finite=False)[0]
    return a[:a.shape[1]]


def build(n=12,mu=.42,s=1.4,jj=2,grid=None):
    if grid is None:
        grid=[0,.00006,.00018,.0005,.0013,.0035,.009,.024,.061,.15,.35,.62,.83,1.]
    return [cell(Kerr(s),l,r,n,mu,jj) for l,r in zip(grid,grid[1:])]


def singular(ops,sigma):
    # QR out all interior amplitudes for fixed values/slopes at interfaces.
    x=sigma/.004
    y=[]
    for k,(a,b,c) in enumerate(ops):
        R=qr(a+x*(b+x*c))[-60:,-60:]
        y.append(R)
    q=len(y)
    M=np.zeros((q*60,(q+1)*30))
    for k,r in enumerate(y): M[k*60:k*60+60,k*30:k*30+60]=r
    R=qr(M)
    # Smallest singular value relative to the next independent direction.
    vals=linalg.svdvals(R,check_finite=False)
    return vals[-1], vals[-2]


def locate(ops,lo=.0025,hi=.00315):
    def objective(sigma):
        return singular(ops,sigma)[0]**2
    res=optimize.minimize_scalar(objective,bounds=(lo,hi),method='bounded',options={'xatol':1.e-13})
    return res.x,*singular(ops,res.x)


def check():
    from tensor_wave import ricci
    mu=np.array([-.8,-.15,.4,.77])
    with (HERE.parent/'qnm_axis'/'modes.csv').open() as f:
        growth={float(r['tau']):float(r['sigma']) for r in csv.DictReader(f)}
    # From the monotone spin match checked in qnm_throat.
    spin={0.:1.4,.1:1.4002985418457499,-.1:1.3996943370873889,.25:1.4007330612696525}
    for tau,s in spin.items():
        res=np.max(abs(ricci(*unpack(Kerr(s).jet([0.,.001,.13,.71,.948],mu)))))
        assert res<1.e-9
        for n,x in ([(8,.42),(12,.42),(16,.42),(20,.42),(21,-.67)] if not tau else [(17,.42),(21,-.67)]):
            q=build(n,x,s)
            rate,a,b=locate(q)
            L=singular(q,.0025)[0]
            R=singular(q,.0031)[0]
            if n>=16:
                assert a<1.e-8 and min(L,R)>1.e-6 and b>1.e-5
                if not tau:
                    assert abs(rate-growth[tau])<5.e-9
            yield dict(tau=tau,s=s,n=n,mu=x,kerr=rate,exterior=growth[tau],ratio=growth[tau]/rate,
                       minimum=a,next=b,left=L,right=R,bg_ein=res)


if __name__=='__main__':
    writer=None
    for r in check():
        if writer is None:
            writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
            writer.writeheader()
        writer.writerow(r)
        sys.stdout.flush()
