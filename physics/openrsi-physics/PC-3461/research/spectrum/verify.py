"""Replay the two order-one BF proofs, charge comparisons and seed signs.

This step requires only Python and python-flint. It does not call a numerical
eigensolver or assume the precomputed spectra. For the separate n=4 result
run transverse_shift.py with SymPy.
"""
from flint import arb
from audit_existence import certify
from audit_bound import bound as invariant_bound
from weyl_bound import bound as fourier_bound
from matched import compare
from seed import test


def run():
    if not __debug__:
        raise RuntimeError('Verification requires Python assertions. Disable optimization.')
    test()
    for tau,center,trial,upper,lo,hi in [
        (-6,'0.26802678662712',invariant_bound,'-0.25045','7.69e-6','7.70e-6'),
        (4,'0.26947633363258',fourier_bound,'-0.25078','-2.97e-7','-2.95e-7')
    ]:
        print('Checking exact order-one solution at tau =',tau)
        endpoints = certify(tau)
        delta = compare(endpoints,center)
        assert arb(lo)<delta<arb(hi)
        _, mass, quotient = trial(tube='1e-9')
        assert mass>0 and quotient<arb(upper)<-arb(1)/4
        print('Rayleigh upper bound',quotient.upper())
        print('PASS  exact profile, equal-spin Kerr match, area difference and BF violation')


if __name__=='__main__':
    run()
