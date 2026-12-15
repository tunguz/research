"""Explicit growing gravitational eigenfunction in the selected end phase.

This is a single separated, noncompact mode. Its scale kappa fixes the
boundary phase. It is distinct from both compact packets in the notes.
"""
import csv
from functools import lru_cache
import mpmath as mp
import numpy as np
from data import HERE, eigenmode, angular_fields


@lru_cache(maxsize=200)
def coefficients(lam,r,v,kappa=1.):
    """f, F, J and f_rr at fixed v in the regular ingoing chart, r>=0."""
    if not (lam<-.25 and r>=0 and kappa>0):
        raise ValueError('Need lambda < -1/4, r >= 0 and kappa > 0.')
    with mp.workdps(60):
        l,k,u = mp.mpf(float(lam)),mp.mpf(kappa),mp.mpf(v)
        if not r:
            f = mp.sqrt(mp.pi/(2*k))*mp.exp(k*u)
            F = 2*k*f/l
            J = -4*k*k*f/(l*(2-l))
            rr = l*(l-2)*f/(4*k*k)
        else:
            z = 1/mp.mpf(r)
            # Additional precision for cancellation towards the horizon.
            with mp.extradps(max(0,int(6*mp.log10(k*z)))):
                nu = mp.j*mp.sqrt(-l-mp.mpf('.25'))
                B = mp.besselk(nu,k*z).real
                Bp = -mp.besselk(nu+1,k*z).real
                factor = mp.sqrt(z)*mp.exp(k*(u+z))
                f = factor*B
                fz = factor*(B/(2*z)+k*Bp)  # at fixed static time
                F = (k*f-fz)/l
                J = (2*(1/z-k)*F-f/z**2)/(2-l)
                rr = 2*z**3*(1+k*z)*(k*f+fz)+l*z**2*f
        values = np.array([float(s) for s in (f,F,J,rr)])
        if not np.isfinite(values).all():
            raise OverflowError('Rescale the amplitude for large advanced time.')
        return values


def fields(tau,x,r,v,phi2=0.,kappa=1.,degree=36):
    """Return real metric and radiative Weyl block in (dv, dr, e^i eta)."""
    _,_,p,l,_ = eigenmode(tau,degree)
    f,F,J,rr = coefficients(l,r,v,kappa)
    Y,Z,M = angular_fields(tau,x,degree)
    phase = np.exp(1j*p*phi2)
    h = np.zeros((5,5),dtype=complex)
    h[0,0] = J*M
    h[0,2:] = h[2:,0] = -F*Z
    h[2:,2:] = f*Y
    return (phase*h).real, -.5*rr*(phase*Y).real


def check():
    cols = [(i,j) for i in (0,2,3,4) for j in (0,2,3,4) if j>=i]
    wc = [(i,j) for i in range(3) for j in range(i,3)]
    with (HERE/'growing.csv').open('w',newline='') as stream:
        out = csv.writer(stream,lineterminator='\n')
        out.writerow(['tau','x','r','v','phi2','lambda','kappa']+
                     [f'h_{i}{j}' for i,j in cols]+[f'weyl_{i+2}{j+2}' for i,j in wc])
        for tau in (-6,4):
            _,_,p,lam,_ = eigenmode(tau)
            a = coefficients(lam,0.,0.)
            b = coefficients(lam,1.e-9,0.)
            assert max(abs((a-b)/a))<1.e-8
            for x in (-.5,0.,.5):
                for phi in ([0.] if not p else [0.,np.pi/(2*p)]):
                    for r in (0.,.25,1.,4.):
                        h0,w0 = fields(tau,x,r,0.,phi)
                        for v in (-1.,0.,1.):
                            h,w = fields(tau,x,r,v,phi)
                            np.testing.assert_allclose(h,np.exp(v)*h0,atol=1.e-13)
                            np.testing.assert_allclose(w,np.exp(v)*w0,atol=1.e-13)
                            out.writerow([tau,x,r,v,phi,lam,1.]+[h[i,j] for i,j in cols]+
                                         [w[i,j] for i,j in wc])
            assert np.linalg.norm(fields(tau,.5,0.,0.)[1])>1.e-4
            print('PASS  growing separated metric, tau',tau,'horizon coefficients',a)


if __name__=='__main__':
    check()
