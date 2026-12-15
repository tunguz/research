"""Radial checks for the two reconstructed gravitational modes.

The numerical examples use the computed eigenvalues, separately from the
analytic reasoning for all lambda < -1/4. See radial.md. No data are downloaded.
"""
from functools import lru_cache
from pathlib import Path
import csv

import mpmath as mp
import numpy as np
from scipy.special import digamma, gamma, roots_legendre
import sympy as sp


def identities():
    v, r, l, t, z, y = sp.symbols('v r lambda T z y')
    f = sp.Function('f')(v,r)
    dr, dv = (lambda w: sp.diff(w,r)), (lambda w: sp.diff(w,v))

    def kg(w):
        return 2*dv(dr(w))+dr(r*r*dr(w))-l*w

    def hertz(w):
        return 2*dv(dr(w))+r*r*dr(dr(w))-2*r*dr(w)+(2-l)*w

    def zero(w):
        assert sp.cancel(w)==0

    P = sp.Function('P')(v,r)
    zero(dr(dr(hertz(P)))-kg(dr(dr(P))))
    F = (2*dv(f)+r*r*dr(f))/l
    J = (2*r*F-r*r*f-2*dv(F))/(2-l)
    zero(dr(F)-f-kg(f)/l)
    zero(dr(J)-F-(2*r*kg(f)-2*dv(kg(f)))/(l*(2-l)))
    xx = (z*z+y*y-t*t)/(2*z*y)
    zero(z*z*(sp.diff(xx,t)**2-sp.diff(xx,z)**2)-(1-xx**2))
    zero(z*z*(sp.diff(xx,t,2)-sp.diff(xx,z,2))+2*xx)
    print('PASS  neutral reduction, inverse map and characteristic Green kernel identities')


@lru_cache(maxsize=4)
def coefficients(l):
    a = .5+1j*np.sqrt(-l-.25)
    b = a.conjugate()
    n = np.arange(224)
    c = np.cumprod(np.r_[1.,(n*(n+1.)-l)/(n+1.)**2])
    # DLMF 15.8.10 on the two sides of the logarithmic branch point.
    const = 2*digamma(n+1.)-2*digamma(n+a).real
    log_part = const*c[:-1]
    far = np.cumprod(np.r_[1., (n+a)**2/((n+1.)*(n+2*a))])
    factor = gamma(b-a)*np.cos(np.pi*a)/gamma(b)**2
    return a,c,log_part,far,factor


def legendre(h,l):
    """Real continuous-log convention for P_nu(xi), h=(1+xi)/2.

    The value at xi=-1 itself is singular. No quadrature node is placed there.
    """
    h = np.asarray(h,dtype=float)
    assert (h<=1).all() and (h!=0).all()
    a,c,d,b,factor = coefficients(l)
    value = np.empty_like(h)
    polyval = np.polynomial.polynomial.polyval
    right = h>=.5
    value[right] = polyval(1-h[right],c)
    mid = (h<.5)&(h>=-.6)
    q = h[mid]
    value[mid] = ((polyval(q,d)-np.log(abs(q))*polyval(q,c))
                  /abs(gamma(a))**2)
    left = h<-.6
    t = 1-h[left]
    value[left] = 2*(factor*t**(-a)*polyval(1/t,b)).real
    return value


def check_special(l):
    """Check both rims of the branch cut, and both sides of r=0."""
    mp.mp.dps = 48
    lam = mp.mpf(l)
    beta = mp.sqrt(-lam-mp.mpf('.25'))
    a = mp.mpf('.5')+1j*beta
    h = np.array([1.,.99,.5,.1,1.e-7,-1.e-7,-.6,-.61,-2.,-13.,-1.e7])
    ref = np.array([float(mp.re(mp.hyp2f1(a,1-a,1,1-mp.mpf(q)))) for q in h])
    diff = np.max(abs(legendre(h,l)-ref))
    assert diff<3.e-13
    # Future-smooth separated solution with kappa=1 and v=0.
    def regular(r):
        t = 1/abs(r)
        return (mp.sqrt(t)*mp.exp(t)*mp.re(mp.besselk(1j*beta,t)) if r>0 else
                mp.pi*mp.sqrt(t)*mp.exp(-t)*mp.re(mp.besseli(1j*beta,t)))
    def ode(r):
        return r*r*mp.diff(regular,r,2)+(2*r+2)*mp.diff(regular,r)-lam*regular(r)
    residual = max(abs(ode(mp.mpf(t))) for t in ('-.75','-.08','.08','.75'))
    assert residual<mp.mpf('1e-40')
    c = [mp.sqrt(mp.pi/2)]
    for n in range(8):
        c.append((lam-n*(n+1))*c[-1]/(2*(n+1)))
    h = mp.mpf('.001')
    err = max(abs(regular(r)-mp.polyval(c[::-1],r)) for r in (h,-h))
    assert err<mp.mpf('1e-24')
    print('  Green kernel max error %.2g, Bessel residual %.2g, horizon jets %.2g'
          %(diff,residual,err))
    # Example with a finite wall z_b=exp(-82). Solve in log argument
    # because the roots are exponentially small at these beta values.
    guess = mp.log(2)+(mp.arg(mp.gamma(1+1j*beta))-mp.pi)/beta
    K = lambda w: mp.re(mp.besselk(1j*beta,mp.exp(w)))
    assert K(guess-1)*K(guess+1)<0
    root = mp.findroot(K,(guess-1,guess+1))
    assert abs(K(root))<mp.mpf('1e-39')
    print('  Illustrative wall zero, log(kappa*z_b) %.8f, kappa %.6g'
          %(root,mp.exp(root+82)))


@lru_cache(maxsize=16)
def gauss(n):
    return roots_legendre(n)


def mollifier(t):
    inside = abs(t)<1.
    return np.where(inside,np.exp(-1/np.where(inside,1-t*t,1.)),0.)


def packet(w, derivatives=False):
    """Logarithmic profile g(w) and optional derivatives through third order."""
    w = np.asarray(w)
    nodes,weights = gauss(128)
    mass = weights @ mollifier(nodes)
    low = np.clip(w-80.,-1.,1.)
    high = np.clip(w+80.,-1.,1.)
    half = (high-low)/2
    s = ((low+high)/2)[...,None]+half[...,None]*nodes
    # Use the full interval on empty intersections, then multiply by zero.
    s = np.where(half[...,None]==0,0.,s)
    c = np.pi/160
    arg = c*(w[...,None]-s)
    weight = mollifier(s)*weights
    g = np.sum(np.cos(arg)*weight,axis=-1)*half/mass
    if not derivatives:
        return g
    gp = -c*np.sum(np.sin(arg)*weight,axis=-1)*half/mass
    def edge(u):
        q = np.where(abs(u)<1,1-u*u,1.)
        b = np.where(abs(u)<1,np.exp(-1/q)/mass,0.)
        return np.array([b,-2*u*b/q**2])
    gpp,gppp = c*(edge(w-80)+edge(w+80))-c*c*np.array([g,gp])
    return np.array([g,gp,gpp,gppp])


def incoming(T,z,l,n=72):
    """Initial velocity propagator before the first reflected front."""
    assert 0<T<z
    nodes,weights = gauss(n)
    y = z+T*nodes
    h = 1+((z-y)**2-T*T)/(4*z*y)
    return T/2*np.sum(weights*np.sqrt(y)*packet(np.log(y))*legendre(h,l))


def horizon(v,r,l,n=72):
    """Initial velocity propagator after contact with the outer boundary.

    v, r and solution here mean v/exp(79), r*exp(79) and H/exp(3*79/2).
    Domain chosen to include the reflected front y=v within the packet,
    and to keep the other front outside its support.
    """
    assert .85<=v<=1.15 and abs(r)<=.12
    # t=log(y/v). Factoring 1+xi avoids cancellation near t=0.
    def integrand(t):
        h = -.5*np.expm1(-t)*(1+.5*r*v*(1+np.exp(t)))
        return np.exp(1.5*t)*packet(79+np.log(v)+t)*legendre(h,l)
    # Split at the support edges and the logarithm. t=+/-s^4 at the latter.
    nodes,weights = gauss(n)
    u = (nodes+1)/2
    ans = np.sum(2*weights*u**3*(integrand(u**4)+integrand(-u**4)))
    endpoints = [-160-np.log(v),-158-np.log(v),-48.,-12.,-1.,1.,2-np.log(v)]
    for a,b in zip(endpoints,endpoints[1:]):
        if a==-1.:
            continue
        ans += (b-a)/2*np.sum(weights*integrand(a+(b-a)*u))
    return .5*v**1.5*ans


def check_propagation(l):
    """Differentiate the velocity propagator to recover zero initial velocity."""
    mp.mp.dps = 48
    p = .5+1j*mp.pi/160
    beta = mp.sqrt(-mp.mpf(l)-mp.mpf('.25'))
    a,b = [(.5+sgn*1j*beta-p)/2 for sgn in (-1,1)]
    # In this domain of dependence g is exactly a constant times cos.
    T,z,d = .7,1.25,.0006
    val = sum(w*incoming(T+j*d,z,l) for j,w in
              [(-2,1),(-1,-8),(1,8),(2,-1)])/(12*d)
    ref = packet(np.array(0.))*float(mp.re(z**p*mp.hyp2f1(a,b,.5,(T/z)**2)))
    assert abs(val-ref)<3.e-10
    # Evolve through r=0 after the outer front has reached the horizon.
    # Check the undifferentiated propagator equation with fourth-order stencils.
    d = .005
    d1 = np.array([1,-8,0,8,-1])/(12*d)
    d2 = np.array([-1,16,-30,16,-1])/(12*d*d)
    worst = 0.
    for r in (-.08,0.,.08):
        zeta = d*np.arange(-2,3)
        m = np.array([[horizon(1+s,r+t,l) for t in zeta] for s in zeta])
        eq = 2*d1@m@d1 + r*r*(m[2]@d2)+2*r*(m[2]@d1)-l*m[2,2]
        worst = max(worst,abs(eq))
        assert abs(d1@m[:,2])>1.e-4
    assert worst<5.e-8
    print('  Direct propagation error %.2g, horizon PDE residual %.2g'
          %(abs(val-ref),worst))


if __name__=='__main__':
    identities()
    with (Path(__file__).resolve().parents[1]/'spectrum'/'fourier_grid.csv').open() as fp:
        rows = list(csv.DictReader(fp))
    for name,a in [('n1_-6_N80',0),('n1_4_N80',2)]:
        row = next(r for r in rows if r['profile']==name and int(r['a'])==a and int(r['b'])==-a)
        l = float(row['lambda1'])
        print(name,'lambda',l)
        check_special(l)
        check_propagation(l)
