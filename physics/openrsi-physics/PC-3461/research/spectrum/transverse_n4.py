"""Numerical cross-check of the exact n=4 BF shift by independent collocation."""
import numpy as np
from numpy.polynomial import Chebyshev
from backgrounds import setup, kerr
from transverse import solve


def profile(tau, alpha, order):
    s, transform = setup(order)
    from physics import mp, quadrature, kerr as kerr_charges
    t, a = mp.mpf(tau), mp.mpf(alpha)
    x, i = s.x, s.mid
    u, v = s.D1[i], s.D4[i]/24
    def constraint(g):
        w = s.D3.dot(g)/g
        dw = (v/g).dot(s.D3) - v*w/g
        return np.array([u.dot(g)-a*t, v.dot(w)-t],dtype=object),np.vstack([u,dw])
    guess = mp.mpf(5)/16+t*(x**7/672-x**5/416+5*x**3/4576+a*x)
    g,_ = s.solve(guess,constraint,tol=mp.mpf('1e-45'),maxit=12)
    f = s.diagnostics(g)
    p, q, qp, k = [f[key] for key in ('P','Q','Q1','K')]
    w = f['G3']/g
    assert sum(l*r<0 for l,r in zip(w,w[1:]))==4
    assert min(g)>0 and min(p)>0 and min(k)>0 and min(q[1:-1])>0
    b = q.copy()
    b[0], b[-1] = -qp[0]/2, qp[-1]/2
    b[1:-1] /= 1-x[1:-1]**2
    def cheb(y):
        return Chebyshev(np.array(transform.dot(y),dtype=float))
    _, left, right = quadrature(g,p,qp,k[i])
    def residual(m,z):
        _, jl, jr = kerr_charges(m,z)
        return jl-left,jr-right
    m,z = mp.findroot(residual,(mp.mpf(5)/16,(a+mp.mpf(5)/41184)*t))
    new = dict(G=cheb(g), B=cheb(b), P=cheb(p), K=float(k[i]), m=float(m), z=float(z))
    return new, float(max(abs(k-k[i])))


if __name__=='__main__':
    for order in (32,48):
        for a in ('0','-0.0005'):
            for t in ('0.5','1'):
                p,drift = profile(t,a,order)
                data,asym,defect = solve(p,24,64)
                e,r = data['DR']
                shift = (e[0]+0.25)/float(t)**2
                matched = kerr(p['m'],p['z'])
                kd,_,_ = solve(matched,24,64)
                ek = kd['DR'][0][0]
                assert ek > -0.25 and (shift>0 if a=='0' else shift<0)
                print(order,a,t,'lambda',e[0],'matched',ek,'coefficient',shift,
                      'residual',r[0],'K drift',drift,flush=True)
