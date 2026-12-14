"""Direct five-dimensional check of a reconstructed metric perturbation.

Coordinates (v, r, x, phi^1, phi^2). The Fourier phase is suppressed.
No gauge conditions are used in the curvature calculation. See einstein.md.
"""
from math import factorial, comb
import csv
from pathlib import Path
from functools import lru_cache
import sys
import numpy as np
from scipy.special import gammaln, eval_jacobi, poch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'spectrum'))
from backgrounds import load
from fourier import tensors, assemble, wave


class Jet:
    """Univariate Taylor series in x-x0 through fourth order."""
    __array_priority__ = 10000
    def __init__(self,*c):
        self.v=np.array([*c,*([0]*(5-len(c)))],dtype=complex)
    def __add__(self,o):
        if not isinstance(o, Jet): o=Jet(o)
        return Jet(*(self.v+o.v))
    __radd__=__add__
    def __neg__(self): return Jet(*(-self.v))
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return (-self)+o
    def __mul__(self,o):
        if isinstance(o,Jet): return Jet(*np.convolve(self.v,o.v)[:5])
        return Jet(*(self.v*o))
    __rmul__=__mul__
    def __pow__(self,p):
        # x^p via the binomial formula around the center.
        u=Jet(0,*(self.v[1:]/self.v[0]))
        y=Jet(1)
        for k in reversed(range(1,5)):
            y=1+y*u*((p-k+1)/k)
        return y*(self.v[0]**p)
    def __truediv__(self,o): return self*o**(-1)
    def __rtruediv__(self,o): return self**(-1)*o
    def der(self): return Jet(*(self.v[1:]*np.arange(1,5)))
    def integ(self): return Jet(0,*(self.v[:-1]/np.arange(1,5)))


@lru_cache(maxsize=12)
def mode(tau, degree, level=0):
    name,fn,a={-6:('n1_-6_N64','audit_profiles.json',0),
                4:('n1_4_N80','fourier_profiles.json',2),
                0:('n1_0','profiles.json',0)}[tau]
    bg=load(name,HERE.parent/'spectrum'/fn)
    M,km=assemble(bg,a,-a,degree,max(68,degree*2+20))
    assert abs(km)<1.e-13
    lam,vec=np.linalg.eigh((M+M.conj().T)/2)
    _,p=wave(bg,np.zeros(1),a,-a)
    V=vec[:,level].reshape((5,degree+1))
    return bg,a,float(p[0]),float(lam[level]),V


def jacobi(x,a,V,b=None):
    """Matrix of Taylor jets of GY_DR in the orthonormal frame."""
    if b is None: b=-a
    r,l=abs(b-np.arange(-2,3))[:,None],abs(a-np.arange(-2,3))[:,None]
    n=np.arange(V.shape[-1])[None,:]
    norm=np.exp(.5*(np.log(2*n+r+l+1)-(r+l+1)*np.log(2.)
             +gammaln(n+r+l+1)+gammaln(n+1)-gammaln(n+r+1)-gammaln(n+l+1)))
    coeff=[]
    for q in range(5):
        y=np.where(n>=q,eval_jacobi(np.maximum(n-q,0),r+q,l+q,x.v[0].real),0.)
        coef=poch(n+r+l+1,q)/(2**q*factorial(q))
        coeff.append((V*norm*y*coef).sum(axis=1))
    channels=[(1-x)**(i/2)*(1+x)**(j/2)*Jet(*v)
              for i,j,v in zip(r[:,0],l[:,0],zip(*coeff))]
    return [[sum(y*t[i,j] for y,t in zip(channels,tensors())) for j in range(3)] for i in range(3)]


@lru_cache(maxsize=8)
def charged_mode(tau,degree,a,b):
    bg=mode(tau,degree)[0]
    M,km=assemble(bg,a,b,degree,max(68,degree*2+20))
    lam,vec=np.linalg.eigh((M+M.conj().T)/2)
    return bg,a,b,float(lam[0]),vec[:,0].reshape((5,degree+1)),float(km)


def angular(data,x0,weight=1,flip=False):
    """Metric ingredients in local shear coordinates.

    metric() sets flip=True. Other weight/flip values are negative controls.
    """
    bg,a,p,_,V=data[:5]
    charged = len(data)>5
    b=-a
    m=0.
    if charged:
        b=p
        m,u=wave(bg,np.array([x0]),a,b)
        p=u[0]

    x=Jet(x0,1)
    G,B,P=[Jet(*(bg[name].deriv(j)(x0)/factorial(j) for j in range(5))) for name in ('G','B','P')]
    # Local angular shear omega(x0)=0 shifts p2 by -p1*omega(x0).
    omega=(bg['K']**.5/(G*P*P)).integ()
    A=(1-x*x)*B/G
    Y=jacobi(x,a,V,b)
    if flip:
        Y=[[y*(1 if (i==0)==(j==0) else -1) for j,y in enumerate(row)] for i,row in enumerate(Y)]
        p,m=-p,-m
    e=[[A**(-.5),0,0],[0,0,(A/P)**.5],[0,P**.5,P**.5*omega]]
    T=[[G**(weight-1)*sum(e[k][i]*e[l][j]*Y[k][l] for k in range(3) for l in range(3))
        for j in range(3)] for i in range(3)]
    z=Jet(0)
    gamma=[[1/A,z,z],[z,P,omega*P],[z,omega*P,A/P+P*omega*omega]]
    inv=[[A,z,z],[z,1/P+omega*omega*P/A,-omega*P/A],[z,-omega*P/A,P/A]]
    # On the section det(gamma)=1. The second term in divT corrects the
    # free lower index of the tensor and only contributes in slot x.
    def div(U):
        return ((A*U[0]).der()+1j*p*sum(c*u for c,u in zip(inv[2],U))
                +1j*m*sum(c*u for c,u in zip(inv[1],U)))
    divT=[div(row) for row in T]
    divT[0]+=sum(inv[i][j].der()*T[i][j] for i in range(3) for j in range(3))/2
    C=T[1]
    Z=[c+G*d for c,d in zip(C,divT)]
    W=[c-A*G.der()*row[0] for c,row in zip(C,T)]
    L=Z[1]+div([G*u for u in Z])+G*div(W)
    return G,P,gamma,T,C,Z,L,(p if not charged else (m,p))


def radial(lam,r0=1.,packet=True,length=160,sigma=0.):
    """Euler powers for local Cauchy jets of the AdS2 potential J.

    Uses ordinary derivatives at T=0, v=-1/r0.  A pair of conjugate
    powers gives the real initial data on the interior of the packet.
    """
    if packet:
        p=-.5+1j*np.pi/length
        delta=p*(p+1)-lam
        c=np.zeros(5,dtype=complex)
        c[0]=(lam-2*p*p)/(lam*(2-lam))
        c[1]=-2*(p+1)*delta/(lam*(2-lam))
        for i in range(3):
            c[i+2]=((p+i)*(p+i+1)-lam)*c[i]+4*c[i+1]
    else:
        p=-.5+np.sqrt(.25+lam+0j)+1j*sigma
        c=np.array([1/((p+1)*(p+2)),0,0,0,0],dtype=complex)
    D=np.zeros((5,5),dtype=complex)
    D[:,0]=c
    for j in range(4):
        for i in range(4-j):
            D[i,j+1]=(p+i+2-j)*D[i,j]-D[i+1,j]
    assert abs(D[0,2]-1)<1.e-13 and abs(D[1,2])<1.e-13
    for i,j in np.ndindex(D.shape):
        D[i,j]*=r0**(p+i+2-j)
    return D.real if packet else D


def packet_derivatives(lam,y):
    """Cauchy jets at log R=y after the dilation r=R/exp(y), v=exp(y)*v_old.

    The common normalization exp(y/2) removes the packet's R^(-1/2)
    growth. Only the envelope and mollifier come from the data generator.
    """
    from data import envelope, mollifier, width, freq
    def bump2(t):
        if abs(t)>=1: return 0.
        u=1-t*t
        return mollifier(t)[0]*(4*t*t/u**4-2/u**2-8*t*t/u**3)
    z=list(envelope(y))
    z.append(freq*(bump2(y-width/2)+bump2(y+width/2))-freq**2*z[2])
    # u[n] = (d/dlog r)^n f at r=1, T=0, with the normalization above.
    u=np.array([sum(comb(n,j)*(-.5)**(n-j)*z[j] for j in range(n+1)) for n in range(5)])
    delta=u[2:]+u[1:-1]-lam*u[:-2]
    D=np.zeros((5,5))
    # D[i,j] = partial_v^i partial_r^j J. Only i+j<=4, i<=2 needed.
    D[0,:]=( (lam*u[0]-2*u[2])/(lam*(2-lam)),
             u[1]/lam,u[0],u[1],2*u[2]-lam*u[0])
    D[1,:4]=(-2*(delta[1]+delta[0])/(lam*(2-lam)),delta[0]/lam,0,-delta[0])
    D[2,:3]=(((lam-8)*delta[0]-8*delta[1]-2*delta[2])/(lam*(2-lam)),
             (delta[1]+2*delta[0])/lam,delta[0])
    return D


def metric(data,x0,packet=True,r0=1.,weight=1,flip=True,lam_error=0.,y=None):
    """Return g,h and all first and second partials at T=0, r=r0."""
    G,P,gamma,T,C,Z,L,p=angular(data,x0,weight,flip)
    m=0.
    if isinstance(p,tuple):
        if packet: raise ValueError('Charged test requires a stationary power')
        m,p=p
    if y is None:
        D=radial(data[3]+lam_error,r0,packet,sigma=m)
    else:
        assert not m and packet and r0==1.
        D=packet_derivatives(data[3]+lam_error,y)
    unit=np.zeros((3,3))
    unit[0,0]=1.
    def times_r(V):
        ans=r0*V.copy()
        ans[:,1]+=V[:,0]
        ans[:,2]+=2*V[:,1]
        return ans
    J,F,f=[D[:3,j:j+3] for j in range(3)]
    fields=[]
    for index in range(2):
        pieces=[np.zeros((5,)*(n+2),dtype=complex) for n in range(3)]
        def add(i,j,value,V):
            for n,mat in enumerate(pieces):
                for dirs in np.ndindex((5,)*n):
                    if 3 in dirs and not m: continue
                    t,u,v,w=(dirs.count(k) for k in (0,1,2,4))
                    coef=(1j*p if index else 0)**w*(1j*m if index else 0)**dirs.count(3)*value.v[v]*factorial(v)*V[t,u]
                    mat[dirs+(i,j)]+=coef
                    if i!=j:mat[dirs+(j,i)]+=coef
        if not index:
            add(0,0,P-G,times_r(times_r(unit)))
            add(0,1,G,unit)
            for i in range(3):
                add(0,2+i,gamma[1][i],times_r(unit))
                for j in range(i,3):add(2+i,2+j,gamma[i][j],unit)
        else:
            add(0,0,C[1],times_r(times_r(f)))
            add(0,0,Z[1],-2*times_r(F))
            add(0,0,L,J)
            for i in range(3):
                add(0,2+i,C[i],times_r(f))
                add(0,2+i,Z[i],-F)
                for j in range(i,3):add(2+i,2+j,T[i][j],f)
        fields.append(pieces)
    return fields


def curvature(g,h):
    """Coordinate Riemann and its exact first variation, all indices down."""
    b,d,dd=g
    v,w,ww=h
    I=np.linalg.inv(b)
    J=-np.einsum('ij,jk,kl->il',I,v,I)
    def first(d):
        return (d+d.swapaxes(-2,-3)-np.moveaxis(d,-3,-1))/2
    # first(d)_{abc} = gamma_{c,ab}
    A,C=first(d),first(w)
    def antisym(u):
        return u-u.swapaxes(-1,-2)
    def second(dd):
        # R_abcd = d_c Gamma_{a,bd} - d_d Gamma_{a,bc}
        return antisym(first(dd).transpose(3,1,0,2))
    def product(L,D,E):
        return antisym(np.einsum('ij,adi,bcj->abcd',L,D,E))
    R=second(dd)+product(I,A,A)
    U=second(ww)+product(J,A,A)+product(I,C,A)+product(I,A,C)
    def ric(i,Y):
        return np.einsum('ac,abcd->bd',i,Y)
    return R,U,ric(I,R)+b,ric(I,U)+ric(J,R)+v


def maxabs(t):
    return np.max(abs(t))


def gauge_control(g,R):
    """A linear vector field vanishing at the point is a pure-gauge control."""
    jac=np.random.default_rng(151).standard_normal((5,5))
    jac[0,1]=0.  # ensures (L_xi g)_rr=0 throughout the chart
    def act(t):
        return sum(np.moveaxis(np.einsum('a...,ai->i...',np.moveaxis(t,n,0),jac),0,n)
                   for n in range(t.ndim))
    h=[act(t) for t in g]
    _,U,_,V=curvature(g,h)
    assert h[0][1,1]==0
    assert maxabs(U-act(R))<1.e-10 and maxabs(V)<1.e-10
    assert maxabs(U[1,2:,1,2:])<1.e-10


def compare(tau,x,y,degree,d,h,U):
    """Compare the coordinate calculation in this file with data.initial."""
    from data import initial,eigenmode
    bg,_,p,_,V=eigenmode(tau,degree)
    phase=np.vdot(d[4],V)
    assert abs(abs(phase)-1)<1.e-9
    # Local omega=0. Duals of r dv, dr/r, e^a_i(dx^i+K^i r dv).
    P=bg['P'](x)
    A=(1-x*x)*bg['B'](x)/bg['G'](x)
    E=np.array([[1,0,0,-1,0],[0,1,0,0,0],[0,0,A**.5,0,0],
                [0,0,0,0,(P/A)**.5],[0,0,0,P**(-.5),0]])
    def transform(mat):
        return np.einsum('ai,bj,ij->ab',E,E,mat)
    fields=[transform(h[0]),transform(h[1][0]),transform(U[1,:,1,:])[2:,2:]]
    err=0.
    for phi in ((0.,np.pi/(2*p)) if p else (0.,)):
        target=initial(tau,x,y,phi,degree)
        for v,w,s in zip(fields,target,(1,-1,1)):
            err=max(err,maxabs((phase*np.exp(1j*p*phi)*v).real-np.exp(s*y/2)*w))
    return err


def run(tau,degree,packet=True,labels=None):
    d=mode(tau,degree) if labels is None else charged_mode(tau,degree,*labels)
    grid=(-.90,-.75,-.5,-.31,0.,.31,.5,.75,.90)
    radii=(0.,-40.,40.,-79.65,79.65,-80.25,80.25,-82.,82.) if packet else (None,)
    max_g=max_h=max_U=diff=0.
    for x in grid:
        for y in radii:
            g,h=metric(d,x,packet=packet,y=y)
            R,U,E,V=curvature(g,h)
            max_g=max(max_g,maxabs(E))
            max_h=max(max_h,maxabs(V))
            max_U=max(max_U,maxabs(U[1,2:,1,2:]))
            assert maxabs(h[0][1])==0
            assert abs(np.einsum('ij,ij',np.linalg.inv(g[0]),h[0]))<1.e-11
            assert maxabs(U[1,2:,1,2:]+h[2][1,1,2:,2:]/2)<1.e-11
            if packet:
                diff=max(diff,compare(tau,x,y,degree,d,h,U))
                if abs(y)>81:
                    assert max(maxabs(t) for t in h)==0
                if y==0:
                    gauge_control(g,R)
    assert max_g<1.e-11 and max_U>.01 and diff<1.e-9
    if degree==36: assert max_h<1.e-8
    a,b=(d[1],-d[1]) if labels is None else labels
    return dict(tau=tau,a=a,b=b,profile='packet' if packet else 'power',
                degree=degree,lambda1=d[3],samples=len(grid)*len(radii),
                max_background_residual=max_g,max_linear_residual=max_h,
                max_abs_delta_R_rarb=max_U,max_data_difference=diff if packet else '')


def main():
    if not __debug__:
        raise RuntimeError('Einstein checks require Python assertions. Disable -O.')
    rows=[]
    for tau in (-6,4):
        for n in (18,24,30,36):
            rows.append(run(tau,n))
        rows.append(run(tau,36,packet=False))
        for labels in ((1,0),(2,0),(3,1)):
            rows.append(run(tau,36,packet=False,labels=labels))
        d=mode(tau,36)
        errors=[]
        for bad in (dict(flip=False),dict(weight=0),dict(lam_error=.02)):
            _,_,_,V=curvature(*metric(d,.31,y=0.,**bad))
            errors.append(maxabs(V))
        assert min(errors)>.001
        print('Negative controls at tau',tau,'omit pullback / omit G / shift lambda',errors)
    with (HERE/'einstein.csv').open('w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
    for r in rows:
        print('{tau} ({a},{b}) {profile} d={degree} max residual {max_linear_residual:.2e}'.format(**r))


if __name__=='__main__':
    main()
