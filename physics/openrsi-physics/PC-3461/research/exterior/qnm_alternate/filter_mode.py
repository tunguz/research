"""Off-node field equations, bulk gauge test and normalizable stress test.

Coordinates (v,z,mu,psi,phi), zero phi wave number. Spectral convention
exp(-i*omega*v + 2i*K*psi). See README.md for what each test can exclude.
"""
import numpy as np

e=np.einsum


def unpack(jets, lam=0):
    """Flatten the mesh and enforce the harmonic v derivatives explicitly."""
    h,d,t=jets
    h=h.reshape(-1,5,5)
    dtype=np.result_type(h,lam)
    D=np.zeros((len(h),5,5,5),dtype=dtype)
    T=np.zeros((len(h),5,5,5,5),dtype=dtype)
    if d.shape[-3]==5:
        D[:]=d.reshape(D.shape)
        T[:]=t.reshape(T.shape)
    else:
        D[:,1:3]=d.reshape(len(h),2,5,5)
        T[:,1:3,1:3]=t.reshape(len(h),2,2,5,5)
    D[:,0]=lam*h
    T[:,0]=T[:,:,0]=lam*D
    return h,D,T


def observer(I,boundary=False):
    """Positive cometric by reversing a timelike cotangent direction."""
    # dv is null in GNC. dv-alpha dz is timelike also at the future horizon.
    v=I[:,:,0]
    if not boundary:
        alpha=I[:,0,1]/(1+np.maximum(I[:,1,1],0))
        v=v-alpha[:,None]*I[:,:,1]
        d=-v[:,0]+alpha*v[:,1]
    else:
        d=-v[:,0]
    if np.min(d)<=0:
        raise ArithmeticError("time slice is not spacelike")
    return I+2*v[:,:,None]*v[:,None,:]/d[:,None,None]


def magnitude(J,h):
    """Frame norm of a covector or covariant 2-tensor on each sample."""
    if h.ndim==3:
        norm=e("nij,nij->n",h.conj(),J@h@J).real
    else:
        norm=e("ni,nij,nj->n",h.conj(),J,h).real
    return np.sqrt(np.maximum(0,norm))


def lower(d):
    return .5*(d.swapaxes(-3,-2)+np.moveaxis(d,-3,-1)-d)


def lin_einstein(bg,H):
    """Differentiate the coordinate Ricci tensor, without any gauge reduction."""
    g,d,dd=bg
    h,u,uu=H
    I=np.linalg.inv(g)
    A=e('nia,najk->nijk',I,lower(d))
    DA=e('nia,nxajk->nxijk',I,lower(dd)-e('nxab,nbjk->nxajk',d,A))
    B=e('nia,najk->nijk',I,lower(u)-e('nab,nbjk->najk',h,A))
    DB=e('nia,nxajk->nxijk',I,lower(uu)-e('nxab,nbjk->nxajk',d,B)
         -e('nxab,nbjk->nxajk',u,A)-e('nab,nxbjk->nxajk',h,DA))
    E=(4*h+e('naaij->nij',DB)-e('njaia->nij',DB)
       +e('naab,nbij->nij',B,A)+e('naab,nbij->nij',A,B)
       -e('najb,nbia->nij',B,A)-e('najb,nbia->nij',A,B))
    gauge=e('njk,nijk->ni',I,B)
    return E,e('nij,nj->ni',g,gauge),e('nij,nij->n',I,h)


def invariant(bg,H,lam):
    """Local test for pure gauge. Returns h-L_Xg and the scaled condition number.

    X matches the vA block and two independent components of the angular Gram
    matrix. Choose the better-conditioned local patch at each point.
    """
    if not lam:
        raise ValueError("Nonzero frequency required for the bulk gauge test.")
    g,d,dd=bg
    h,u,_=H
    i=np.array([0,0,0,3,3,4])
    j=np.array([0,3,4,3,4,4])
    def orbit(dg,g):
        return (dg[...,i,j]+lam*(g[...,:,i]*(j==0)+g[...,:,j]*(i==0))).swapaxes(-2,-1)
    A=orbit(d,g)
    DA=orbit(dd,d)
    # Select two rows with the largest 2x2 Jacobian. Only the two base
    # coordinates occur in these rows. This avoids inverting an arbitrary
    # singular pair of scalar labels.
    Q=A[:,3:,1:3].real
    omitted=np.argmax(abs(np.cross(Q[:,:,0],Q[:,:,1])),axis=1)+3
    pts,rows=np.nonzero(np.arange(6)[None,:]!=omitted[:,None])
    L=A[pts,rows].reshape(-1,5,5)
    DL=DA[pts,:,rows].reshape(-1,5,5,5).swapaxes(1,2)
    rhs=h[pts,i[rows],j[rows]].reshape(-1,5)
    drhs=u[pts,:,i[rows],j[rows]].reshape(-1,5,5).swapaxes(1,2)
    scales=np.maximum(1e-100,np.linalg.norm(L,axis=2))
    B=L/scales[:,:,None]
    cond=np.linalg.cond(B)
    inv=np.linalg.pinv(B,rcond=1e-13)/scales[:,None,:]
    X=e('nij,nj->ni',inv,rhs)
    DX=e('nij,nkj->nki',inv,drhs-e('nkij,nj->nki',DL,X))
    term=DX@g
    return h-e('nk,nkij->nij',X,d)-term-term.swapaxes(1,2),cond


def stress(bg,H):
    """Leading FG coefficient in the compactified representative, and Ward rows."""
    G,DG,_=bg
    h,dh,_=H
    I=np.linalg.inv(G)
    n=-I[:,:,1]
    dn=-e('nij,nkjl,nl->nki',I,DG,n)
    hnn=e('ni,nij,nj->n',n,h,n)
    dhnn=e('ni,nkij,nj->nk',n,dh,n)+2*e('nki,nij,nj->nk',dn,h,n)
    ids=[0,2,3,4]
    def section(A):
        return A[...,ids,:][...,ids]
    g=section(G)
    d=section(DG[:,ids])
    T=section(h)+hnn[:,None,None]*g/4
    DT=(section(dh[:,ids])+hnn[:,None,None,None]*d/4
        +dhnn[:,ids,None,None]*g[:,None]/4)
    j=np.linalg.inv(g)
    ga=e('nia,najk->nijk',j,lower(d))
    p=e('naxi,naj->nxij',ga,T)
    div=e('nxi,nxij->nj',j,DT-p-p.swapaxes(-1,-2))
    trace=e('nij,nij->n',j,T)
    lor=e('ni,nij->nj',n,h)
    lor[:,1]-=e('nij,nij->n',I,h)
    return T,trace,div,lor,g


def boundary_report(mode,mu):
    z=np.ones(1)
    bg=unpack(mode.bg.jet(z,mu,compact=True))
    H=unpack(mode.jet(z,mu,scaled=True),-1j*mode.omega)
    t,tr,div,lor,g=stress(bg,H)
    K=observer(np.linalg.inv(g),True)
    J=observer(np.linalg.inv(bg[0]))
    hnorm=max(np.max(magnitude(J,H[0])),1.e-200)
    tnorm=np.max(magnitude(K,t))
    # The normalized stress tests are undefined on pure-gauge data.
    size=tnorm if tnorm>1e-13*hnorm else np.nan
    return dict(stress=tnorm/hnorm,bdy_trace=max(abs(tr))/size,
                ward=max(magnitude(K,div))/size,bdy_lorenz=max(magnitude(J,lor))/hnorm)


def report(mode,z=None,mu=None):
    """Peak frame norms relative to the peak mode size on supplied samples.

    No angular endpoints. Use interior z samples. Grid is a tensor product.
    """
    if z is None: z=np.linspace(.07,.93,11)
    if mu is None: mu=np.polynomial.legendre.leggauss(15)[0]
    z=np.atleast_1d(z)
    mu=np.atleast_1d(mu)
    lam=-1j*mode.omega
    bg=unpack(mode.bg.jet(z,mu,compact=False))
    H=unpack(mode.jet(z,mu),lam)
    J=observer(np.linalg.inv(bg[0]))
    E,C,tr=lin_einstein(bg,H)
    size=max(np.max(magnitude(J,H[0])),1e-200)
    result=dict(ein=max(magnitude(J,E))/size,lorenz=max(magnitude(J,C))/size,
                trace=max(abs(tr))/size)
    if lam and not getattr(mode,'K',0):
        h,cond=invariant(bg,H,lam)
        valid=cond<1e8
        if np.any(valid):
            result.update(physical=np.max(magnitude(J,h)[valid])/size,
                          usable=valid.mean())
    result.update(boundary_report(mode,mu))
    return {k:float(v) for k,v in result.items()}


def orbit_signal(mode,z=None,mu=None):
    """Gauge-independent angular residual divided by peak full tensor norm.

    Project the angular block orthogonally to both background derivatives,
    using the positive axial metric to take the inner product. Valid also
    for zero frequency. A nonzero result suffices to exclude pure gauge.
    """
    z=np.linspace(.3,.85,9) if z is None else np.atleast_1d(z)
    mu=np.polynomial.legendre.leggauss(15)[0] if mu is None else np.atleast_1d(mu)
    g,d,_=unpack(mode.bg.jet(z,mu,compact=False))
    h=unpack(mode.jet(z,mu),-1j*mode.omega)[0]
    J=observer(np.linalg.inv(g))
    K=getattr(mode,'K',0)
    if K:
        # The phase annihilator on the complexified Killing orbits. Its
        # Hermitian metric comes from the positive observer metric.
        L=np.zeros((5,2),complex)
        L[0,0],L[3,0],L[4,1]=2*K,mode.omega,1
        G=L.conj().T@np.linalg.inv(J)@L
        F=L@np.linalg.inv(np.linalg.cholesky(G)).conj().swapaxes(-1,-2)
        matrices=np.concatenate((d[:,1:3],h[:,None]),axis=1)
        normalized=F[:,None].swapaxes(-1,-2)@matrices@F[:,None]
    else:
        M=g[:,3:,3:]
        R=np.linalg.inv(np.linalg.cholesky(M))
        matrices=np.concatenate((d[:,1:3,3:,3:],h[:,None,3:,3:]),axis=1)
        normalized=R[:,None]@matrices@R[:,None].swapaxes(-1,-2)
    components=np.stack((normalized[:,:,0,0],np.sqrt(2)*normalized[:,:,0,1],
                         normalized[:,:,1,1]),axis=-1)
    N=np.cross(components[:,0],components[:,1])
    length=np.linalg.norm(N,axis=1)
    valid=length>1e-10*np.linalg.norm(components[:,0],axis=1)*np.linalg.norm(components[:,1],axis=1)
    if not np.any(valid):
        return np.nan
    signal=abs(e('ni,ni->n',N,components[:,2]))[valid]/length[valid]
    return float(np.max(signal)/max(1e-200,np.max(magnitude(J,h))))


def charge_test(mode,n=40):
    """Boundary Ward integral against the three Killing generators.

    Return three absolute integrated currents divided by the peak tensor
    norm times the integrated norm of the corresponding contraction.
    """
    if getattr(mode,'K',0):
        return np.full(3,np.nan)
    mu,w=np.polynomial.legendre.leggauss(n)
    z=np.ones(1)
    bg=unpack(mode.bg.jet(z,mu,compact=True))
    H=unpack(mode.jet(z,mu,scaled=True),-1j*mode.omega)
    t,_,_,_,g=stress(bg,H)
    I=np.linalg.inv(g)
    K=observer(I,True)
    size=np.max(magnitude(K,t))
    if size<1e-13*np.max(magnitude(observer(np.linalg.inv(bg[0])),H[0])):
        return np.full(3,np.nan)
    wt=w*np.sqrt(-np.linalg.det(g))
    flow=(I@t)[:,0]
    scale=np.sqrt(K[:,0,0,None]*np.diagonal(np.linalg.inv(K),axis1=1,axis2=2))
    charges=np.sum(wt[:,None]*flow,axis=0)
    return (abs(charges)/(size*np.sum(wt[:,None]*scale,axis=0)))[[0,2,3]]
