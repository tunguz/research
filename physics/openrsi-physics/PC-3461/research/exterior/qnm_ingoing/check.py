"""Checks of the compactified ingoing metric and its coordinate derivatives."""
import sys
import csv
import numpy as np
from scipy.special import roots_legendre
from gnc import Background, HERE
sys.path[:0] = [str(HERE.parent / p) for p in ('outward','finite','nonlinear')]
from archive import Archive,profile
from tensor_wave import connection, ricci


def peak(x): return float(np.max(abs(x)))


def horizon_check(bg,mu,g,d,dd):
    """Check that r = rho/Gamma removes the mixed meridional term at leading order."""
    if bg.tau:
        G=np.polynomial.Chebyshev(bg._data['G'])
        gamma=G(mu)/4
        logprime=G.deriv()(mu)/G(mu)
    else:
        gamma=np.full_like(mu,1.4/(4*(1+3*1.4)))
        logprime=np.zeros_like(mu)
    F=dd[:,1,1,0,0]/(2*bg.scale**2)
    h=d[:,1,0,3:]/bg.scale
    v=np.linalg.solve(g[:,3:,3:],h[...,None])[...,0]
    k=v*gamma[:,None]
    assert min(gamma)>0
    assert peak(d[:,1,0,2]/bg.scale+logprime)<1e-12
    assert peak(((h*v).sum(axis=1)-F)*gamma-1)<1e-12
    assert peak(k-k[0])<1e-12 and peak(k[:,1])<1e-12
    # At the horizon the physical and compact connections along v coincide.
    # The affine-coordinate connection maps z -> angles -> v -> zero.
    dv=d[:,:,0,:]
    Av=.5*np.linalg.inv(g)@(dv.swapaxes(1,2)-dv)
    assert peak(Av@Av@Av)<1e-13


def physical_residual(bg,z,mu):
    g,d,dd=[v.reshape((-1,)+(5,)*(2+i))
            for i,v in enumerate(bg.jet(z,mu,True))]
    I,A,_=connection(g,d,dd)
    H=A[:,1]  # Hessian(1-z)
    r=np.repeat(1-z,len(mu))[:,None,None]
    return (r*r*(ricci(g,d,dd)-4*g)+r*(3*H+g*np.einsum("pij,pij->p",I,H)[:,None,None])
            +4*(1-I[:,1,1,None,None])*g)


def archive_check(bg):
    path=HERE if bg.tau<0 else HERE.parent/'outward'
    profile(bg.tau,path)
    ref=Archive(path/f'solution_{bg.tau}_{bg.degree}.npz',nq=10)
    r=np.array([.01,.1,.7,1.5,2.,5.,13.,50.,155.])
    t=r/(bg.scale+r)
    g,d,dd=bg.jet(t,ref.x)
    err=np.zeros(3)
    for i,rho in enumerate(r):
        gn,dn,ddn=ref.metric(rho)
        speed=bg.scale/(1-t[i])**2
        acc=2*speed/(1-t[i])
        gn[:,0,1]=gn[:,1,0]=1
        G=g[i].copy()
        G[:,0,1]=G[:,1,0]=1
        D=d[i,:,1:3].copy()
        DD=dd[i,:,1:3,1:3].copy()
        D[:,0,0,1]=D[:,0,1,0]=0
        DD[:,0,0,0,1]=DD[:,0,0,1,0]=0
        D[:,0]/=speed
        DD[:,0,0]-=acc*D[:,0]
        DD[:,0]/=speed
        DD[:,:,0]/=speed
        test=[peak((x-y)/(1+abs(y))) for x,y in zip((G,D,DD),(gn,dn,ddn))]
        err=np.maximum(err,test)
    print('archive g,dg,ddg',err)
    assert max(err)<2e-8


def check(tau,degree=None,scale=1.6):
    bg=Background(tau,degree,scale)
    mu=roots_legendre(12)[0]
    z=np.r_[0.,.12,.4,.6,.8,.9,.98]
    g,d,dd=bg.jet(z,mu,True)
    horizon_check(bg,mu,g[0],d[0],dd[0])
    I,D,DD=bg.inverse(z,mu,True)
    i=np.eye(5)
    assert peak(g@I-i)<1e-12
    der=I[:,:,None]@d+D@g[:,:,None]
    der2=(I[:,:,None,None]@dd+D[:,:,:,None]@d[:,:,None]+D[:,:,None]@d[:,:,:,None]
          +DD@g[:,:,None,None])
    assert peak(der)<1e-10 and peak(der2)<1e-8
    assert peak(I[:,:,0,0])<1e-12
    assert peak(I[:,:,0,1]-1/bg.scale)<1e-12
    assert peak(I[0,:,1,1])<1e-12 and peak(D[0,:,1,1,1])<1e-12
    # Quarter circle in the scale-1.6 chart, plus a typical panel path.
    t=.38*np.exp(-1j*np.linspace(0,np.pi/2,43))
    zc=t/(scale/1.6+(1-scale/1.6)*t)
    bend=.07*(1-1.45j)
    zc=np.r_[zc,np.linspace(0,bend,19),np.linspace(bend,.24,19)]
    hr=peak(physical_residual(bg,zc,mu))
    r=peak(physical_residual(bg,np.r_[z,np.linspace(0,1,137)],mu))
    B=bg.jet(1.,mu,True)[0][0]
    outer=peak(np.linalg.inv(B)[:,1,1]-1)
    print(tau,degree,scale,'Einstein real, complex, asymptotic normal',r,hr,outer)
    assert hr<5e-8 and r<(2.e-6 if tau==.25 else 1e-8)
    assert outer<(2e-7 if tau==.25 else 5e-10)
    if tau:
        archive_check(bg)
        near=Background(tau,degree,scale,outer_trim=5000)
        B1=near.jet(1.,mu,True)[0][0]
        print('change with outer trim',peak(B1-B))
    return dict(tau=tau,degree=bg.degree,scale=scale,clock=bg.clock,rotation=bg.rotation,
                real=r,complex=hr,conformal=outer)


if __name__=="__main__":
    vals=[check(*args) for args in [(0,),(.1,),(.1,20),(.1,28,2.0),(.25,),(-.1,),(-.1,20),
                                    (0,None,4.),(.1,28,4.),(-.1,28,4.)]]
    with (HERE/'checks.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=vals[0].keys(),lineterminator='\n')
        w.writeheader()
        w.writerows(vals)
