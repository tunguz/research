"""Untrusted periodic ansatz. Exact polynomial residuals on a doubled torus."""
from dataclasses import dataclass
from pathlib import Path
from hashlib import sha256
import gzip
import json
from flint import fmpz_poly as Z, arb as R, ctx

ROOT=Path(__file__).resolve().parents[3]
INPUT=ROOT/'plan/centre_cone/results/bondi_stage4_periodic_residual.json.gz'
SHA='97ecbc5132ac6cd877acd44eda080a77b168968f36bbf5a6be2f8108220ef7f8'
RAD=60
TIME=34
STEP=10*RAD+1
BASE=RAD+STEP*TIME
DEN=1<<68


def check(ok,why):
    if not ok:
        raise ArithmeticError(why)


def trial():
    data=INPUT.read_bytes()
    check(sha256(data).hexdigest()==SHA,'proposal identity')
    ansatz=json.loads(gzip.decompress(data))
    check(len(ansatz)==5,'fields')
    fields=ansatz[1:]
    for field,odd in zip(fields,(1,1,0,0),strict=True):
        check(len(field)==RAD+1,'radial degree')
        for row in field:
            check(len(row)==2*TIME+1 and all(type(z) is int for z in row),'mode dimensions')
            check(all(z==0 or j%2==odd for j,z in enumerate(row)),'half-cycle parity')
    return fields


def diff4(field):
    """Integer coefficients of 4 d/dx, including orientation."""
    deriv=[[0]*(2*TIME+1) for j in range(RAD+2)]
    for i in reversed(range(RAD)):
        deriv[i]=[b-2*(i+1)*a for a,b in zip(field[i+1],deriv[i+2],strict=True)]
    check(all(v%2==0 for v in deriv[0]),'Chebyshev endpoint')
    deriv[0]=[v//2 for v in deriv[0]]
    return deriv[:-1]


@dataclass(frozen=True)
class Laurent:
    re:Z
    im:Z
    order:int=1

    def pad(self,n):
        q=n-self.order
        check(0<=q and n<=5,'padding')
        if not q:
            return self
        return Laurent(self.re.left_shift(q*BASE)*DEN**q,self.im.left_shift(q*BASE)*DEN**q,n)

    def __add__(self,other):
        n=max(self.order,other.order)
        a,b=self.pad(n),other.pad(n)
        return Laurent(a.re+b.re,a.im+b.im,n)

    def __sub__(self,other):
        return self+(-1)*other

    def __rmul__(self,n):
        check(type(n) is int,'integer factor')
        return Laurent(n*self.re,n*self.im,self.order)

    def __mul__(self,other):
        n=self.order+other.order
        check(n<=5,'degree')
        p=self.re*other.re
        q=self.im*other.im
        return Laurent(p-q,(self.re+self.im)*(other.re+other.im)-p-q,n)

    def l1(self):
        return R(sum(abs(int(x)) for v in (self.re,self.im) for x in v))/DEN**self.order


def lift(field,diff=False,phase=False):
    rows=diff4(field) if diff else field
    re=[0]*(2*BASE+1)
    im=list(re)
    for i in range(-RAD,RAD+1):
        for j in range(-TIME,TIME+1):
            scale=(1 if diff else 4)*(2 if not i else 1)*(2 if not j else 1)
            a=scale*rows[abs(i)][abs(j)]
            b=0 if j==0 else (-1 if j>0 else 1)*scale*rows[abs(i)][TIME+abs(j)]
            if phase:
                a,b=-j*b,j*a
            k=BASE+i+j*STEP
            re[k],im[k]=a,b
    return Laurent(Z(re),Z(im))


def residuals(fields,frequency):
    Q,q,k,a=map(lift,fields)
    one=Laurent(Z([DEN]).left_shift(BASE),Z([]))
    dx,dy,dk,da=map(lambda f:lift(f,diff=True),fields)
    dt=lift(fields[0],phase=True)
    q2=q*q
    f=(2*k-one)*Q+2*(one+k)*(q2*q)-3*k*q
    radial=(dy+q-Q,dk-(one+k)*(2*q2-k),da-(k-one)*a)
    # Enclose frequency by a dyadic within one 2^-96 unit.
    omega=int((frequency*2**96).mid().floor().unique_fmpz())
    err=abs(frequency-R(omega)/2**96)*dt.l1()
    trans=omega*dt+2**96*((one-a)*dx-a*f)
    return [p.l1().upper() for p in radial]+[(trans.l1()/2**96+err).upper()]


def amplitude(row):
    """Real Fourier l1 with each sine/cosine pair taken in quadrature."""
    return abs(row[0])+sum(R(row[k]**2+row[TIME+k]**2).sqrt() for k in range(1,TIME+1))


def face(fields,frequency):
    rows=[[sum((-1)**i*v for i,v in enumerate(col)) for col in zip(*f,strict=True)]
          for f in fields]
    den=1<<64
    harmonic=R(rows[0][1]**2+rows[0][TIME+1]**2).sqrt()/den
    rows[0][1]=rows[0][TIME+1]=0
    return [harmonic,harmonic*frequency]+[amplitude(row)/den for row in rows]


def envelopes(fields,nr=1536,nt=256):
    """Interpolate on rectangles in phase and radial angle, with global C2 costs."""
    from flint import arb_mat
    check(nr>=32 and nt>=32,'mesh')
    rising=[(R(j)/nr).cos_pi() for j in range(nr+1)]
    angles=arb_mat([[t.chebyshev_t(k) for k in range(RAD+1)] for t in rising])
    phases=arb_mat([[((R(i*j)/nt).cos_pi() if i<=TIME else
                   (R((i-TIME)*j)/nt).sin_pi()) for j in range(nt)] for i in range(2*TIME+1)])
    ranges=[]
    for field,mult in zip(fields[:3]+[diff4(fields[0])],(1,1,1,4),strict=True):
        den=mult<<64
        d2angle=sum(i*i*abs(z) for i,row in enumerate(field) for z in row)
        d2phase=sum((j if j<=TIME else j-TIME)**2*abs(z)
                    for row in field for j,z in enumerate(row))
        err=R.pi()**2/(8*den)*(R(d2angle)/nr**2+R(d2phase)/nt**2)
        table=(angles*arb_mat(field))*phases
        tops=[max(table[i,j].abs_upper() for j in range(nt)) for i in range(nr+1)]
        ranges.append([((max(tops[i],tops[i+1])/den)+err).upper() for i in range(nr)])
    return [4*(1-r) for r in rising], list(zip(*ranges,strict=True))


def march(edges,bounds,n=6144):
    """Causal Volterra comparison from 6e-6 to 8 on a logarithmic mesh."""
    rr=R('1.02e-11')
    tr=R('5.1e-12')
    x0=R('6e-6')
    face_tol=R('2e-14')
    w=R('1.7e-7')+face_tol+R('1.901')*x0
    z=R('8.5e-8')+face_tol+x0*(w+rr)
    p=R('1.1e-6')+2*face_tol+x0*(R('1.4')*z+rr*(1+x0.exp()))
    step=(8/x0).log()/n
    grid=[x0*(step*i).exp() for i in range(n+1)]
    grid[-1]=R(8)
    check(edges[0].contains(0) and edges[-1].contains(8) and len(edges)==len(bounds)+1
          and all(b>a for a,b in zip(edges,edges[1:])),'radial cover')
    j=0
    prefix=max(p.upper(),z.upper())
    floor=R(1)
    for l,r in zip(grid,grid[1:]):
        while edges[j+1]<l:
            j+=1
        k=j
        while k+1<len(bounds) and not edges[k+1]>r:
            k+=1
        Q,q,K,D=[max(vals) for vals in zip(*bounds[j:k+1],strict=True)]
        q=(q+R('.001')).min(R('.35'))
        K=(K+R('.002')).min(R('.51'))
        A=(2*K-1).max(R(0))
        B=(6*(1+K)*q*q).max(3*K)
        G=((1+K)*(2*Q+3*q)).max(R('1.1')*(Q+D+2*(1+K)*q**3+3*K*q))
        h=r-l
        et=r.exp()
        de=(l*R('.49')).exp().max((l*R('.75')).exp()/R('1.23'))-1
        den=1-h*(A+h*(B+4*q*h*G))/de
        floor=min(floor,den.lower())
        check(h>0 and de>0 and den>0,'Volterra denominator')
        zn=z+h*rr
        pn=p+h*(4*q*zn+rr*(1+et))
        w=((w+h*(B*zn+G*pn+tr*et)/de)/den).upper()
        zn=z+h*(w+rr)
        p=(p+h*(4*q*zn+rr*(1+et))).upper()
        prefix=max(prefix,p,zn.upper())
        z=(((-h).exp()*z+(-(-h).expm1())*(w+rr))).upper()
    return w,z,p,prefix,floor


def run(T,nr=1536,nt=256,n=6144):
    check(T>0 and n>=128,'positive time or mesh')
    freq=R.pi()/T
    fields=trial()
    cost=residuals(fields,freq)
    check(all(v<R('1.02e-11') for v in cost[:3]) and cost[3]<R('5.1e-12'),'residual')
    edges,enclosure=envelopes(fields,nr,nt)
    maxima=[max(y) for y in zip(*enclosure,strict=True)]
    check(all(v<R(b) for v,b in zip(maxima,('.19','.35','.51','.52'),strict=True)),'field')
    # Positivity of the trial k and a follows from their differential residuals.
    error=R('1.02e-11')
    check(R('.25')*(-R('1.51')*8).exp()>8*error and
          (1-R('2e-14'))*(-R(8)).exp()>8*error,'metric positivity')
    w,z,p,prefix,floor=march(edges,enclosure,n)
    check(prefix<R('.00035') and floor>R('.9998') and w<R('.000337'),'comparison')
    return dict(mesh=[nr,nt,n],face=face(fields,freq),residuals=cost,global_bounds=maxima,
                errors=[w,z,p],prefix=[prefix],substitution_loss=[1-floor])
