"""Necessary conditions on exteriors. Run with Python and python-flint.

The exact horizons are enclosed by the existing contraction certificate.
Additional scalar bounds use polynomial coefficients on a partition.
"""
from pathlib import Path
import sys

from flint import arb, arb_poly

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'spectrum'))
from audit_existence import Tube, certify, norm, profile

if not __debug__:
    raise RuntimeError("Enable assertions.")


def positive(tube, cells=256):
    for i in range(-cells+1,cells,2):
        b = tube.p(arb_poly([arb(i)/cells,arb(1)/cells]))
        assert b[0] - norm(b-b[0],1) - tube.err > 0


def evaluate(tau):
    ge, qpe, pe, _, K = certify(tau)
    (g,_,_,_,_,p,_),_ = profile(tau)
    delta = arb('1e-9')
    G = Tube(arb_poly(g),delta)
    P = Tube(arb_poly(p),delta)
    lo,hi = ('1.27','3.03') if tau==-6 else ('1.10','2.01')
    positive(P-G-G*G*arb(lo))
    positive(G*G*arb(hi)-P+G)
    print('tau',tau,'uniform Gaussian null coefficient',lo,'< F <',hi)

    def scalar(g,p):
        return (3*p-4*g)/(2*g**2)-1

    # x=0 is a reflection plane, at x=1 A=0. Hence A*(G')^2=0 at both.
    center=scalar(G.p[0]+arb(0,delta),P.p[0]+arb(0,delta))
    edge=scalar(ge,pe)
    assert center<edge if tau==-6 else edge<center
    print('R(center), R(axis)',center,edge)
    q=-qpe
    U=(4-2*q)/6
    ell=2*ge*pe.sqrt()/q
    width=4*(1-U)/K.sqrt()
    area=ell**2*width/2
    spin=area*ell*width*(q+2*U)/4
    expected = {
        -6: ('0.311754', '1.542307', '3.482279', '10.357711', '20.7154'),
        4: ('-0.631965', '-1.128508', '3.660236', '11.088411', '22.1768'),
    }[tau]
    for value, shown in zip((center,edge,area,spin), expected[:4]):
        assert abs(value - arb(shown)) < arb('1e-6')
    assert 2*spin > arb(expected[4])
    print('area, spin, spin sum',area,spin,2*spin)


if __name__=='__main__':
    for t in (-6,4):
        evaluate(t)
