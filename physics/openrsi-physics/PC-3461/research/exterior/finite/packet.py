"""Local source-preserving gravitational initial data in the exterior chart."""
from drive import HERE, np, metric, sample
from stretch import install
from solve import mesh


def geometry(data,z,mu):
    """ADM data in u=log(x-s) and mu. beta has components (W,V)."""
    s=float(data['s'])
    zz,uu=mesh(z,mu)
    f=sample(data['z'],data['u'],z,mu,data['y'])
    G,h,v=metric(s,zz,uu,f)
    M=G[0][:,1:,1:]
    beta=np.stack(v[-2:],axis=-1)
    db=np.linalg.inv(M)[:,None,:,:]@(G[1][:,:,1:,:1]-G[1][:,:,1:,1:]@beta[:,None,:,None])
    return np.sqrt(v[4]),h[0],M,beta,db[...,0]


Z0=.72
MU0=.70
RAD=np.array([.20,.103])
BOX=np.array([.48,.24])


def bump(data,z,x):
    """d²F/d beta² with F=(1-|L (beta-beta0)|²)_+^12/24."""
    _,_,_,b0,d0=geometry(data,np.array([Z0]),np.array([MU0]))
    L=np.diag(1/RAD)@np.linalg.inv(d0[0].T)
    N,h,M,b,db=geometry(data,z,x)
    v=np.einsum("ij,nj->ni",L,b-b0)
    dist=(v*v).sum(1)
    t=np.maximum(0,1-dist)
    H=L.T@(22*(v[:,:,None]*v[:,None,:])*t[:,None,None]**10
             -np.eye(2)*t[:,None,None]**11)@L
    # P^i_A is a density. P_ij here is delta K, with i on the orbit space.
    root=np.sqrt(np.linalg.det(h)*np.linalg.det(M))
    dens=np.array([[0.,1.],[-1.,0.]])@db@H
    P=h@dens/root[:,None,None]
    contraction=np.einsum('xia,xia->x',dens,db)
    mag2=2*np.einsum('xia,xia->x',P,np.linalg.inv(h)@P@np.linalg.inv(M))
    return N,h,M,b,db,P,mag2,root,dist,contraction


def packet(data,n):
    """Spatial coordinates u,mu.  Normalize max norm of delta K to one."""
    off=np.arange(n)*2/n-1
    u=BOX[0]*off
    x=MU0+BOX[1]*off
    z=1/(1+(1-Z0)/Z0*np.exp(-u))
    N,h,M,b,db,P,mag2,vol,dist,orth=bump(data,z,x)
    J=np.linalg.det(db)
    active=dist<1
    iu,ix=np.nonzero(active.reshape(n,n))
    edge=[abs(off[iu]).max(),abs(off[ix]).max()]
    # Support and rank tests over the sampled patch.
    assert all(a<.80 for a in edge) and np.min(J[active])>0
    assert np.max(abs(orth))<2e-10
    scale=1/np.sqrt(mag2.max())
    P*=scale
    integrand=N*vol*mag2*scale**2
    energy=2*np.prod(2*BOX/n)*integrand.sum()
    # h_ab(0)=0, dt h_ij=2 N P_ij. Make the velocity normal-transverse.
    v=np.zeros((len(N),5,5))
    v[:,3:,1:3]=2*N[:,None,None]*P
    v[:,3:,0]=(v[:,3:,1:3]@b[:,:,None])[...,0]
    v+=v.swapaxes(1,2).copy()
    return z,x,v,dict(E=energy,det_min=J[active].min(),support_u=edge[0],
                      support_mu=edge[1],scale=scale,contract=abs(orth).max()*scale)


if __name__=="__main__":
    install()
    for key in ['fine10','fine25','fine50']:
        a=np.load(HERE/(key+'.npz'))
        z,x,v,stats=packet(a,64)
        print(key, stats)
