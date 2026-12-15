"""Evaluate the open-end solution on r=0 using the Green function in radial.md.

All numbers here use approximate angular eigenmodes. No projection removing
rapidly growing modes is performed on this packet. No reflecting condition
is imposed at the timelike end.
"""
import csv
from pathlib import Path
import numpy as np
from numpy.polynomial.polynomial import polyder, polyval
import data
from radial import packet, gauss, legendre, coefficients, horizon as green_horizon


def legendre_jets(xi,lam):
    """p and its first three xi derivatives on |xi| <= 1/2."""
    assert np.max(abs(np.asarray(xi))) < .501
    c = coefficients(lam)[1]
    return np.array([polyval((1-xi)/2,polyder(c,j,scl=-.5)) for j in range(4)])


def weight_jets(w):
    """A and D^j A, where D=d/dw and A=exp(3w/2)g(w)/2."""
    g,d,e,h = packet(w,derivatives=True)
    return .5*np.exp(1.5*w)*np.array([g,d+1.5*g,e+3*d+2.25*g,
                                      h+4.5*e+6.75*d+3.375*g])


def rule(lo,hi,n,front=None):
    """Composite Gauss rule, with fourth-power substitution at the log front."""
    u,w = gauss(n)
    u,w = (u+1)/2,w/2
    cuts = [-79.,79.,*range(-72,73,12)]
    if front is not None:
        cuts += [front-1,front,front+1]
    cuts = [lo]+sorted(set(c for c in cuts if lo<c<hi))+[hi]
    pairs = []
    for a,b in zip(cuts,cuts[1:]):
        if front is not None and front in (a,b):
            delta = (b-a)*(1 if a==front else -1)*u**4
            pairs.append((front+delta,4*(b-a)*u**3*w,delta))
        else:
            s = a+(b-a)*u
            pairs.append((s,(b-a)*w,s-front if front is not None else s))
    return np.concatenate(pairs,axis=1)


def wave(v,lam,n=160):
    """Return f,F,J at the future Poincaré horizon for this compact packet."""
    v = float(v)
    if not np.isfinite(v) or not lam<-.25:
        raise ValueError("Use finite advanced time and an eigenvalue below the BF bound.")
    end = 81.
    if v<=-np.exp(end):
        return np.zeros(3)
    w0 = np.log(abs(v)) if v else -np.inf
    cut = w0 + np.log(2.)
    values = np.zeros(3)
    if cut > -end:
        # Lower interval y<2|v|. Differentiate in s=log(y/|v|), fixing
        # the moving wave front, and account for the split below.
        lo = -end if v>0 else max(-end,w0)
        w,weight,t = rule(lo,min(end,cut),n,w0)
        a,b,c,d = weight_jets(w)
        h = -.5*np.expm1(-t) if v>0 else .5*(1+np.exp(-t))
        kernel = weight*legendre(h,lam)
        values += np.array([np.sum(kernel*q)/v**j for j,q in
                            enumerate([b,c-b,d-3*c+2*b],1)])
    if cut<end:
        # Upper interval y>2|v|. Differentiating at fixed y avoids large
        # cancellations, especially at v=0.
        w,weight,_ = rule(max(-end,cut),end,n)
        xi = -v*np.exp(-w)
        a = .5*np.exp(1.5*w)*packet(w)
        p = legendre_jets(xi,lam)
        values += np.array([np.sum(weight*a*p[j]*(-np.exp(-w))**j)
                            for j in (1,2,3)])
    if -end<cut<end:
        # Moving split at log(2|v|) in the upper integral.
        a,b,c,_ = weight_jets(cut)
        xi = -.5*np.sign(v)
        p,q,h,_ = legendre_jets(xi,lam)
        values -= np.array([a*p/v, ((b-a)*p+a*xi*q)/v**2,
                           ((c-3*b+2*a)*p+(b-2*a)*xi*q+a*xi**2*h)/v**3])
    return values*np.array([1,2/lam,-4/(lam*(2-lam))])


def metric(tau,x,v,phi2=0.,degree=36,n=160):
    """Real h on r=0 in the regular (dv,dr,e^i) coframe of hertz.md."""
    _,_,p,lam,_ = data.eigenmode(tau,degree)
    Y,Z,L = data.angular_fields(tau,x,degree)
    return combine(wave(v,lam,n),Y,Z,L,p*phi2)


def combine(radial,Y,Z,L,phase):
    f,F,J = radial
    h = np.zeros((5,5),dtype=complex)
    h[0,0] = J*L
    h[0,2:] = h[2:,0] = -F*Z
    h[2:,2:] = f*Y
    return (np.exp(1j*phase)*h).real


def front_test(lam):
    # Independent derivatives in v/e^79 of the velocity integral at r=0.
    grid = np.arange(-4,5)
    delta = .009
    h = np.array([green_horizon(1+i*delta,0,lam) for i in grid])
    weights = np.linalg.solve(grid[None,:]**np.arange(9)[:,None],
                              np.eye(9)[:,1:4]*np.array([1,2,6]))
    ref = (weights.T@h)/delta**np.arange(1,4)
    for w in (-79.,0.,65.,79.,79.6,80.8):
        sign = -1 if w==0 else 1
        val = wave(sign*np.exp(w),lam,80)
        scale = np.exp((np.arange(1,4)-1.5)*w)*np.array([1,lam/2,-lam*(2-lam)/4])
        if w==79.:
            err = np.max(abs(val*scale-ref))
        # For w<=0, f changes by less than one ulp near the derivative
        # stencil. Test only F there and use the exact zero-time check below.
        for i in ((0,1) if w>0 else (1,)):
            pts = [wave(sign*np.exp(w+j*delta),lam,80)[i] for j in grid]
            derivative = np.dot(weights[:,0],pts)/delta
            expected = sign*np.exp(w)*val[i+1]*([lam/2,-(2-lam)/2][i])
            assert abs(derivative-expected)<3.e-7*abs(expected)
    # At v=0 the three moments factor through the mollifier convolution.
    from scipy.integrate import quad
    def mass(a):
        return quad(lambda s: np.exp(a*s-1/(1-s*s)),-1,1,epsabs=1.e-13,
                    epsrel=1.e-13)[0]
    s = np.arange(1,4)
    a = 1.5-s
    k = np.pi/160
    moments = (k*np.cosh(80*a)/(k*k+a*a)) * [mass(z)/mass(0.) for z in a]
    expected = (-1.)**s*legendre_jets(0.,lam)[1:]*moments
    observed = wave(0.,lam,80)*np.array([1,lam/2,-lam*(2-lam)/4])
    np.testing.assert_allclose(observed,expected,rtol=2.e-11,atol=0.)
    assert err<1.e-6
    print('Independent scaled horizon derivative error',err)


def main():
    for y in (-81.,-80.8,-80.,-79.,-1.,0.,1.,79.,80.,80.8,81.):
        np.testing.assert_allclose(packet(np.array(y),derivatives=True),
                                   data.envelope(y),atol=2.e-13,rtol=2.e-13)
    cols = [(i,j) for i in (0,2,3,4) for j in (0,2,3,4) if j>=i]
    logs = [-82,-81,-80,-79,-72,-48,-24,-1,0,1,24,48,72,78,79,80,81,82,90]
    times = sorted([0.]+[s*np.exp(w) for s in (1,-1) for w in logs])
    with (Path(__file__).parent/'radial_horizon.csv').open('w',newline='') as fp:
        out = csv.writer(fp,lineterminator='\n')
        out.writerow(['tau','x','v','phi2','lambda','p2','f','F','J']+
                     [f'h_{i}{j}' for i,j in cols])
        for tau in (-6,4):
            _,_,p,lam,_ = data.eigenmode(tau)
            front_test(lam)
            fields = {x:data.angular_fields(tau,x) for x in (-.35,0.,.35)}
            maxerr = 0.
            for v in times:
                v = float(v)
                r = wave(v,lam,160)
                q = wave(v,lam,112)
                maxerr = max(maxerr,np.max(abs(r-q)/np.maximum(abs(r),1.e-110)))
                for x,(Y,Z,L) in fields.items():
                    for phi2 in ([0.] if p==0 else [0.,np.pi/(2*p)]):
                        h = combine(r,Y,Z,L,p*phi2)
                        assert np.isfinite(h).all()
                        out.writerow([tau,x,v,phi2,lam,p,*r]+[h[i,j] for i,j in cols])
            print('tau',tau,'max nonzero relative change 112 to 160 nodes',maxerr)
            assert maxerr<1.e-8


if __name__=='__main__':
    main()
