"""Fast independent tests on the saved outer fields. No Newton solve required."""
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from balanced import Balanced
from gram import einstein, normalized
from gram_direct import direct
from shoot_wall import wall, quotient
from axes import horizon


def equator(p,y):
    # At the reflection plane radial and angular directions in the orbit
    # space are orthogonal, and the join has zero angular slope. Use only
    # scalar Killing lengths, without the Christoffel or junction formulas.
    z0=p.z[0]
    s=p.s
    dx=s*z0/(1-z0)
    d=s*s*(1+2*s)
    C=2*np.sqrt(2*s*(1+s))*(2/s-1/(s+1))
    rho0=C*quad(lambda x:.5/np.sqrt(x+d/x),s,s+dx)[0]
    rho0*=horizon(p.tau,0.)['G']*(1+3*s)/s
    step=.0005
    r=np.arange(5)*step
    rho=rho0*np.exp(-r)
    z=dx*np.exp(r)/(s+dx*np.exp(r))
    z[0]=z0
    gi,hi=quotient(*wall(p.tau,np.zeros(5),rho,N=p.N))
    go,ho=p.outside(y,z,np.zeros(1))
    def slope(g):
        v=np.log(g[0][:,1,1])
        return np.dot([-25.,48.,-36.,16.,-3.],v)/(12*step)
    inner=-.5*slope(gi)/(rho0*np.sqrt(hi[0][0,0,0]))
    outer=.5*slope(go)/np.sqrt(ho[0][0,0,0])
    return inner,outer


def check_newton():
    # Test the full bordered Jacobian, including both global unknowns,
    # against a directional derivative through metric construction and
    # interpolation without using the Jacobian assembly routines.
    p=Balanced(4,12,5,3)
    y=p.initial.copy()
    delta,(da,dw)=p.direction(y,0.,0.)
    trial=y.astype(complex)+1.e-22j*delta
    p.correct(trial,1.e-22j*da,1.e-22j*dw)
    r=p.operator(p.jet(y))[0]
    d=p.operator(p.jet(trial))[0].imag*1.e22
    c=p.constraints(y)
    dc=p.constraints(trial).imag*1.e22
    assert np.max(abs(r+d))<1.e-8
    assert np.max(abs(c+dc))<1.e-9
    print('PASS  coupled Newton derivative including both matching constraints')


def check(tag):
    with np.load(Path(__file__).with_name('outer_'+tag+'.npz'),allow_pickle=False) as f:
        y=f['fields']
        p=Balanced(int(f['tau']),len(f['z'])-1,len(f['mu']),float(f['depth']),
                   ref_power=int(f['power']),N=int(f['terms']))
        p.factor=np.exp(float(f['log_clock']))
        p.omega=float(f['omega_relative'])
        np.testing.assert_allclose(p.z,f['z'],atol=1.e-14)
        np.testing.assert_allclose(p.u,f['mu'],atol=1.e-14)
    # Both sets of boundary conditions and the two additional scalars.
    b=p.initial.copy()
    p.correct(b,np.log(p.factor),p.omega)
    np.testing.assert_allclose(y[0,~p.active[0]],b[0,~p.active[0]],atol=1.e-13)
    np.testing.assert_allclose(y[-1],b[-1],atol=1.e-13)
    assert abs(p.constraints(y)).max()<1.e-8
    R=p.operator(p.jet(y))[0]
    assert abs(R).max()<2.e-7
    # Compare every Ricci component at points away from the solver grid.
    z=np.exp(-p.depth*np.array([.9999,.83,.5,.2,.07,.013]))
    u=np.array([0.,.05,.37,.61,.855,.981])
    g,h=p.outside(y,z,u)
    e,r=einstein(*g,*h)
    full=np.array([direct(*(v[i] for v in g+h)) for i in range(len(e))])
    delta,v=normalized(g[0],h[0],full[:,:3,:3]-e,full[:,3:,3:]-r)
    diff=max(abs(delta).max(),abs(v).max(),abs(full[:,:3,3:]).max())
    assert diff<1.e-9
    summary=p.stats(y)
    assert summary['ein']<1.e-5 and summary['xi']<1.e-6
    assert summary['metric']<1.e-9 and summary['drift']<1.e-7
    inner,outer=equator(p,y)
    assert abs(outer-inner-summary['equator'])<5.e-8
    assert .05<abs(outer-inner)<.20
    print('PASS',tag,'direct 5D check vs reduced residual %.3g'%diff)
    print('  Equatorial normal derivative of log Hopf length')
    print('  inside %.10g outside %.10g difference %+.10g'%(inner,outer,outer-inner))
    print('  sampled Ric %.3g  metric mismatch %.3g  largest sampled jump %.9g'%
          (summary['ein'],summary['metric'],summary['jump']))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    check_newton()
    for tag in ('minus6','plus4'):
        check(tag)
