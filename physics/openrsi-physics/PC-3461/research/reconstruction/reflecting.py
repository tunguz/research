"""Checks for energy.md and reflecting.md. Also illustrate the initial filter.

The exact filtering of high bound states is analytic. No finite-precision
version of this script enforces an infinite list of spectral orthogonalities.
"""
import csv
from pathlib import Path

import mpmath as mp
import sympy as sp
from flint import arb, ctx

HERE = Path(__file__).resolve().parent


def algebra():
    # The null jet identity rules out an integration function in the
    # angular integral of the gravitational symplectic current.
    d, lam, j = sp.symbols('d lambda j')
    alpha = (j-1)*(j-2)-lam
    assert sp.expand(alpha+2*(j-1) - (j*(j-1)-lam))==0
    assert sp.expand(2-2*(j-1)+2*(j-2))==0
    # The inverse-square differential operator conjugated to log radius.
    m, beta = sp.symbols('m beta')
    expo = d+sp.Rational(1,2)-2*m
    assert sp.expand(-expo*(expo-1)-sp.Rational(1,4)-beta**2
                     + (d-2*m)**2+beta**2)==0
    # P(s)=(1+s/k^2) P(q s) gives the displayed coefficient recurrence.
    q,k = sp.symbols('q k', positive=True)
    for n in range(1,13):
        def coeff(i):
            return k**(-2*i)*q**(i*(i-1)//2)/sp.prod(1-q**l for l in range(1,i+1))
        assert sp.cancel(coeff(n)*(1-q**n)-coeff(n-1)*q**(n-1)/k**2)==0
    print('PASS  jet, conjugation and product identities')


def inequalities():
    # The support-preserving correction changes w,w' by <1e-9.
    ctx.prec=160
    eps=arb('1e-9')
    assert arb('1e-10')/(1-arb('1e-10'))<eps
    assert (arb(4)/3).exp()<4
    nu=arb.pi()/160
    den=(1-nu)*arb(80).sqrt()-arb(162).sqrt()*eps
    num=nu*arb(80).sqrt()+arb(162).sqrt()*eps
    assert den>0 and (num/den)**2<arb('0.000402')
    print('Upper radial derivative quotient after allowed correction',((num/den)**2).upper())
    for tau, margin in ((-6,'0.00045'), (4,'0.00078')):
        # The actual Rayleigh upper bounds are checked by ../spectrum/verify.py.
        assert (num/den)**2-arb(margin)<0
        print('tau',tau,'normalized energy upper bound',((num/den)**2-arb(margin)).upper())


def cut(beta,k0=1):
    """First index that meets (4), for a given phase scale k0."""
    q=mp.exp(-2*mp.pi/beta)
    C=24*18**3*3**6*(9+beta**2)
    log_min=(mp.log(10**10*C/(1-q))+162+9*mp.log1p(9*beta/mp.pi))/2
    return int(mp.ceil((log_min-mp.log(k0))*beta/mp.pi))


def correction(beta, y, N, k0=1, terms=3):
    """Example correction to w(y) away from the two smoothing intervals.

    In |y|<79, w(y) is a constant times cos(pi*y/160). Compute the
    correction in units of this constant using (2). Return the correction
    separately, since adding it to w in double precision loses it.
    """
    if abs(y)>=79:
        raise ValueError('This diagnostic uses the exact interior cosine.')
    q=mp.exp(-2*mp.pi/beta)
    kN=k0*mp.exp(mp.pi*N/beta)
    t=mp.j*mp.pi/160
    a=mp.exp(t*y)
    delta=mp.mpf(0)
    for j in range(1,terms+1):
        a*=(-beta**2-(t-2*(j-1))**2)*mp.exp(-2*y)*q**(j-1)/(kN**2*(1-q**j))
        delta+=a.real
    return delta


def example():
    mp.mp.dps=80
    path=HERE.parent/'spectrum'/'fourier_grid.csv'
    with path.open() as f:
        rows=list(csv.DictReader(f))
    for name,a in [('n1_-6_N80',0),('n1_4_N80',2)]:
        row=next(r for r in rows if r['profile']==name and (int(r['a']),int(r['b']))==(a,-a))
        beta=mp.sqrt(-mp.mpf('.25')-mp.mpf(row['lambda1']))
        N=cut(beta)
        delta=correction(beta,-78,N)
        print('Numerical example',name,'k0 = 1, N =',N,'log k_N =',mp.nstr(mp.pi*N/beta,10),
              'interior correction at y=-78',mp.nstr(delta,8))
        assert abs(delta)<mp.mpf('1e-9')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Leave assertions enabled for verification.')
    algebra()
    inequalities()
    example()
