"""Regular compactified Gaussian-null metric jets for the n=1 branch."""
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp

HERE = Path(__file__).resolve().parent


def _mul(x,y):
    return np.stack((x[0]*y[0],x[1]*y[0]+x[0]*y[1],
                     x[2]*y[0]+2*x[1]*y[1]+x[0]*y[2]))


def _inverse(x):
    return np.stack((1/x[0],-x[1]/x[0]**2,2*x[1]**2/x[0]**3-x[2]/x[0]**2))


def _coord(x):
    return np.stack((x,np.ones_like(x),np.zeros_like(x)))


def _constant(x):
    return np.stack((x,np.zeros_like(x),np.zeros_like(x)))


def _kerr(A,C,z,mu):
    """Build (1-z)^2 g on the compactified affine grid, including both ends."""
    s=1.4
    d=s*s*(1+2*s)
    O=np.sqrt(1+1/(2*s))
    # w = sqrt(x) - rho/C has a regular differential equation where z=1.
    def rhs(t,w):
        y=A*t/C+(1-t)*w
        return (A/C)*d*(1-t)**2/(np.sqrt(1+d*((1-t)/y)**4)+1)/y**4
    if np.iscomplexobj(z):
        sol=solve_ivp(lambda t,u:z*rhs(t*z,u),(0.,1.),np.full(z.shape,np.sqrt(s)+0j),
                      method="DOP853",rtol=3e-14,atol=1e-15)
    else:
        sol=solve_ivp(rhs,(0.,1.),[np.sqrt(s)],method="DOP853",rtol=3e-14,
                      atol=1e-15,dense_output=True)
    if not sol.success:
        raise ArithmeticError(sol.message)
    w=sol.y[:,-1] if np.iscomplexobj(z) else sol.sol(z)[0]
    wp=rhs(z,w)
    r=1-z
    y=A*z/C+r*w
    yp=A/C-w+r*wp
    ypp=-2*(A/C)*d*r**2*(y+r*yp)/(y**5*np.sqrt(1+d*(r/y)**4))
    Y=np.stack((y,yp,ypp))
    X=_mul(Y,Y)
    R=-_coord(z)
    R[0]+=1
    R2=_mul(R,R)
    W=X-s*R2
    B=X+d*_mul(_mul(R2,R2),_inverse(X))
    BW=C*O*_mul(W,_constant(np.ones_like(z))+s*_mul(R2,_inverse(X)))
    G=C*C/(2*s)*_mul(_mul(W,W),_inverse(X))
    P=_coord(mu)
    I=_constant(np.ones_like(mu))
    Q=I-_mul(P,P)
    out=np.zeros((3,3,len(z),len(mu),5,5),dtype=z.dtype)
    for i,j,u,v in [(0,0,G,I),(0,1,_constant(A*np.ones_like(z)),I),
                    (0,3,BW,I),(0,4,BW,P/2),(2,2,X,_inverse(Q)/4),
                    (3,3,B,I),(3,4,B,P/2),(4,4,X,Q/4),(4,4,B,_mul(P,P)/4)]:
        out[...,i,j]+=np.einsum('au,bv->abuv',u,v)
        if i!=j:
            out[...,j,i]=out[...,i,j]
    return out


def _pack(c,z,compact):
    """Reduce the two-variable tensor jet to (g,dg,ddg)."""
    if not compact:
        r=1-z
        c[2]=(c[2]+4*c[1]/r[None,:,None,None,None]+6*c[0]/r[None,:,None,None,None]**2)
        c[1]+=2*c[0]/r[None,:,None,None,None]
        c/=r[None,None,:,None,None,None]**2
    g=c[0,0]
    d=np.zeros(g.shape[:2]+(5,5,5),dtype=g.dtype)
    dd=np.zeros(g.shape[:2]+(5,5,5,5),dtype=g.dtype)
    d[:,:,1],d[:,:,2]=c[1,0],c[0,1]
    dd[:,:,1,1],dd[:,:,2,2]=c[2,0],c[0,2]
    dd[:,:,1,2]=dd[:,:,2,1]=c[1,1]
    return g,d,dd


class Background:
    """Coordinates v,z,mu,psi,phi.  rho = scale*z/(1-z), AdS radius 1."""
    def __init__(self,tau=.1,degree=None,scale=1.6,outer_trim=None):
        self.tau=float(tau)
        self.scale=float(scale)
        if self.scale<=0:
            raise ValueError('Positive compactification scale required')
        if self.tau==0.:
            s=1.4
            self.degree=0
            self.clock=2*np.sqrt(2*s*(1+s))*(2/s-1/(1+s))
            self.rotation=self.clock*np.sqrt(1+1/(2*s))
        else:
            self._load(degree,outer_trim)

    def jet(self,z,mu,compact=False):
        """Return g, dg, ddg, derivative slots before tensor slots.

        Leading axes enumerate the Cartesian product of z and mu.  Use
        compact=True for (1-z)^2 g, including derivatives of this factor.
        """
        z=np.atleast_1d(np.asarray(z,complex if np.iscomplexobj(z) else float))
        mu=np.atleast_1d(np.asarray(mu,float))
        if z.ndim!=1 or mu.ndim!=1 or np.any(abs(mu)>=1) or np.any(((z.real<0)|(z.real>1))&(abs(z)>.45)):
            raise ValueError('Need 1D 0<=z<=1, |mu|<1')
        if not compact and np.any(z==1):
            raise ValueError('Please specify compact=True at infinity')
        c=(_kerr(self.scale,self.clock,z,mu) if self.tau==0.
           else self._numerical(z,mu))
        return _pack(c,z,compact)

    def inverse(self,z,mu,compact=False):
        """Return inverse metric and derivatives in the same array convention."""
        g,d,dd=self.jet(z,mu,compact=compact)
        i=np.linalg.inv(g)
        r=i[:,:,None]
        di=-r@d@r
        s=di[:,:,:,None]@d[:,:,None]@r[:,:,:,None]
        ddi=-s-s.swapaxes(2,3)-r[:,:,:,None]@dd@r[:,:,:,None]
        return i,di,ddi

    def frequency(self,omega_v,m_psi=0):
        """From exp(-i omega_v v+i m_psi psi) to unit mean lapse frequency."""
        return (omega_v+m_psi*self.rotation)/self.clock

    def _load(self,degree,outer_trim):
        import csv
        import json
        import sys
        previous=sys.path.copy()
        try:
            sys.path.insert(0,str(HERE.parent/'nonlinear'))
            import shoot
        finally:
            sys.path[:]=previous
        self._shoot=shoot
        outward=HERE if self.tau<0 else HERE.parent/'outward'
        self.degree=int(degree or {-.1:28,.1:28,.25:16}[self.tau])
        with np.load(outward/f'solution_{self.tau}_{self.degree}.npz') as archive:
            self._s=archive['s']
            self._a=float(archive['scale'])
            terms=archive['terms']
            self._taylor=np.vstack((np.zeros_like(terms[0]),terms))
            self._panels=archive['p']
        with (outward/'moments.csv').open() as f:
            row,=[r for r in csv.DictReader(f) if float(r['tau'])==self.tau
                  and int(r['n'])==self.degree and float(r['rho'])==1.e6]
        self.clock=float(row['meanN'])
        self.rotation=float(row['meanQ'])
        self._data=next(iter(json.loads((outward/f'new_{self.tau}.json').read_text()).values()))
        # Extend the very last 1.6e-6 in the native compact coordinate.
        # Match the value, slope and second derivative from the last panel.
        limit=1.e6 if outer_trim is None else float(outer_trim)
        if not 2<=limit<=1.e6:
            raise ValueError("Requires 2<=outer_trim<=1.e6 in affine radius")
        self._limit=1/(1+self._a/limit)
        self._limit_jet=self._state(np.array([self._limit]))[:,0]

    def _state(self,t):
        """Return state and two derivatives in native t=rho/(rho+a)."""
        import numpy.polynomial.polynomial as po
        import numpy.polynomial.chebyshev as ch
        X=np.zeros((3,len(t),self._taylor.shape[1]),dtype=t.dtype)
        inside=abs(t)<=1/(1+self._a/np.exp(self._s[0]))
        if inside.any():
            for j in range(3):
                X[j,inside]=po.polyval(t[inside],po.polyder(self._taylor,j)).T
        if np.any((~inside)&(t.imag!=0)):
            raise ValueError('Complex contour must remain inside the Taylor patch')
        outside=np.where((~inside)&(t.real<=self._limit))[0]
        if len(outside):
            b=t[outside].real
            s=np.log(self._a*b/(1-b))
            panels=np.clip(np.searchsorted(self._s,s)-1,0,len(self._s)-2)
            for k in np.unique(panels):
                mask=panels==k
                rows=outside[mask]
                center=(self._s[k+1]+self._s[k])/2
                half=(self._s[k+1]-self._s[k])/2
                a=(s[mask]-center)/half
                for j in range(3):
                    X[j,rows]=ch.chebval(a,ch.chebder(self._panels[k],j,scl=1/half)).T
            h=(b*(1-b))[:,None]
            X[2,outside]=(X[2,outside]-(1-2*b[:,None])*X[1,outside])/h**2
            X[1,outside]/=h
        at_end=t.real>self._limit
        if at_end.any():
            d=(t[at_end].real-self._limit)[:,None]
            a,b,c=self._limit_jet
            X[0,at_end]=a+d*(b+d*c/2)
            X[1,at_end]=b+d*c
            X[2,at_end]=c
        return X

    def _angles(self,mu):
        """Physical angular coframe and horizon coefficients before radial powers."""
        d=self._data
        G,B,P=(np.polynomial.Chebyshev(d[k]) for k in ['G','B','P'])
        def fields(a):
            return np.array([a.deriv(i)(mu) for i in range(3)])
        def root(a):
            r=np.sqrt(a[0])
            return np.stack((r,.5*a[1]/r,.5*a[2]/r-.25*a[1]**2/r**3))
        m=_coord(mu)
        q=_constant(np.ones_like(mu))-_mul(m,m)
        Q=_mul(q,fields(B))
        g,gs,p=fields(G),fields(G.deriv()),fields(P)
        U=root(_mul(Q,_inverse(g)))
        ell=G(1)*np.sqrt(P(1))/B(1)
        K=np.sqrt(d["K"])
        D=4*(1-2*G.integ(lbnd=0)(1))/K
        w=(2*G.integ(lbnd=0)(mu)-Q[1]+Q[0]*(g[1]/g[0]+p[1]/p[0]))/K
        dw=K*_inverse(_mul(g,_mul(p,p)))
        W=np.stack([w,dw[0],dw[1]])
        A=np.zeros((3,len(mu),5,5))
        A[0,:,0,0]=4
        A[:,:,2,2]=_inverse(U)
        A[:,:,3,4]=ell*_mul(U,_inverse(root(p)))
        A[:,:,4,3]=ell*D*root(p)
        A[:,:,4,4]=ell*_mul(W,root(p))
        bg=np.zeros((3,len(mu),10))
        bg[0,:,4]=np.sqrt(3)
        bg[:,:,1]=-_mul(U,_mul(gs,_inverse(g)))
        bg[:,:,3]=_mul(root(p),_inverse(g))
        bg[:,:,0]=_mul(p,_inverse(_mul(g,g)))-_inverse(g)
        return A,bg

    def _numerical(self,z,mu):
        a,A=self._a,self.scale
        b=A/a
        r=1+(b-1)*z
        t=b*z/r
        dt=b/r**2
        d2t=-2*(b-1)*dt/r
        x=self._state(t)
        x[2]=dt[:,None]**2*x[2]+d2t[:,None]*x[1]
        x[1]*=dt[:,None]
        frame,bg=self._angles(mu)
        basis=self._shoot.basis(mu,self.degree)
        idx=np.cumsum([u.shape[-1] for u in basis])[:-1]
        coefs=np.split(x,idx,axis=2)
        f=np.stack([np.einsum("ark,mbk->abrm",v,h)
                    for v,h in zip(coefs,basis)],axis=-1)
        f[0]+=bg[:,None]
        Q=np.einsum("abrmi,ikl->abrmkl",f,self._shoot.E)
        def term(j,k,l):
            return (frame[j].swapaxes(-1,-2)@Q[:,k]@frame[l])/4
        V=np.stack([term(0,0,0),
                    term(1,0,0)+term(0,1,0)+term(0,0,1),
                    term(2,0,0)+term(0,2,0)+term(0,0,2)
                    +2*(term(1,1,0)+term(0,1,1)+term(1,0,1))],axis=1)
        dR=np.stack((r,np.full_like(z,b-1),np.zeros_like(z)))
        J=np.stack((A*_coord(z),dR,dR,dR,dR),axis=-1)
        D=_mul(J[:,:,:,None],J[:,:,None,:])
        V=_mul(V,D[:,None,:,None,:,:])
        V[0,0,:,:,0,1]=V[0,0,:,:,1,0]=A
        return V
