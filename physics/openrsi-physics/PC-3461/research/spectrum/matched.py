"""Interval comparison with the homogeneous Kerr throat at the same spins.

See ../physics.md (1) for the conventions and charge formulas. Run with
python-flint and the certified profiles used by audit_existence.py.
"""
from flint import arb
from audit_existence import certify


def affine(m):
    area = (2*m**3*(1-2*m)).sqrt()/(1-3*m)**2
    spin = area*((1-2*m)*(1-m)).sqrt()/(1-3*m)
    return area, spin


def compare(endpoint, nominal):
    g, d, p, _, K = endpoint
    # Reflection symmetry makes left and right charges identical.
    q = -d
    assert q>0
    U = (4-2*q)/6
    width = 4*(1-U)/K.sqrt()
    ell = 2*g*p.sqrt()/q
    area = ell**2*width/2
    spin = area*ell*width*(q+2*U)/4

    center = arb(nominal)
    eps = arb('1e-13')
    assert affine(center-eps)[1]<spin<affine(center+eps)[1]
    m = center+arb(0,eps)
    x = m/(1-3*m)
    # Outside the j=2 BF band, below even the start of the j>=3 bands.
    assert arb(5)/9<x<arb(11)/7
    ratio = area/affine(m)[0]-1
    print('area, common dimensionless spin',area,spin)
    print('matched m, X',m,x)
    print('relative area excess',ratio)
    return ratio


if __name__=='__main__':
    neg = compare(certify(), '0.26802678662712')
    assert arb('7.69e-6')<neg<arb('7.70e-6')
    pos = compare(certify(4), '0.26947633363258')
    assert arb('-2.97e-7')<pos<arb('-2.95e-7')
