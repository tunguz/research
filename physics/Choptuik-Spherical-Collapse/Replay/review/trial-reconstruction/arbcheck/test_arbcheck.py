"""Differential tests, including intentionally unsound replacements."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from flint import arb, acb, ctx
import pytest

from . import differential as checks
from . import integer_oracle as oracle
from . import raw_cases as raw


def test_exact_grid_corner_operations():
    vals = (F(-1,3), F(-1,7), F(1,17), F(11,19), F(7,4))
    for a,b in product(vals,repeat=2):
        x,y = map(checks.fixed,(a,b))
        pairs = [(x+y,a+b),(x-y,a-b),(x*y,a*b)]
        if b > 0:
            pairs.append((x/y,a/b))
        for t,q in pairs:
            assert t.lo <= oracle.S*q <= t.hi


def test_radial_against_rational_recurrence():
    for x in raw.X_VALUES:
        z = (x-1)/(x+1)
        coeff, denom = oracle.radial_weights(z.numerator,z.denominator,41)
        left, right = F(1), z
        for i,a in enumerate(coeff):
            assert F(a,denom) == (2 if i else 1)*left
            left,right = right,2*z*right-left


def test_oracle_axes_and_identities():
    for n in (6,48):
        ring = oracle.circle(n)
        for i,(c,s) in enumerate(ring):
            j = (c*c+s*s)
            assert j.lo <= oracle.S <= j.hi
            if i % (n//2) == 0:
                assert c.lo == c.hi and s.lo == s.hi
    for t in (F(1,2), F(2,3), F(7,4), F(2)):
        a = oracle.exp(oracle.log(checks.fixed(t)))
        assert a.lo <= oracle.S*t <= a.hi
        assert a.hi-a.lo < 1<<24


def test_stationary_points():
    c, s = checks.trig_image(F(-2), F(-3,2))
    assert s.lo == -oracle.S and s.hi < 0
    c, s = checks.trig_image(F(0), F(2))
    assert c.hi == s.hi == oracle.S
    c, s = checks.trig_image(F(-9), F(5))
    assert c.hi == s.hi == -c.lo == -s.lo == oracle.S
    with ctx.workprec(384), pytest.raises(ArithmeticError):
        # Both endpoints of sin on [0,2] fit but sin(pi/2) is missing.
        _, s = checks.trig_image(F(0), F(2))
        checks.Audit().check("missed maximum",arb((15,-5),(15,-5)),s)


def test_reject_malformed():
    with pytest.raises(ValueError):
        oracle.Box(9,1)
    with pytest.raises(ValueError):
        oracle.ONE / oracle.Box(-1,1)
    with pytest.raises(ValueError):
        oracle.log(oracle.ZERO)
    with pytest.raises(ValueError):
        raw.require_hash(b"invalid", raw.RT_HASH)
    with pytest.raises(ValueError):
        raw.parse_field(b"(((0,0)))",0)


def test_reject_invalid_references():
    with ctx.workprec(384), pytest.raises(ValueError):
        checks.Audit().check("reversed",arb(1),2,1)
    with ctx.workprec(384), pytest.raises(ValueError):
        checks.Audit().check("inexact",arb(1),1.0)


@pytest.mark.parametrize("fault",("narrow","signed","conjugate","nan","wide"))
def test_detect_unsound(fault):
    with ctx.workprec(384):
        audit = checks.Audit()
        with pytest.raises(ArithmeticError):
            if fault == "narrow":
                # [-1,3] times -2 must include both -6 and +2.
                audit.check("negative scalar",arb(-2,3),-6,2)
            elif fault == "signed":
                audit.check("wrong sign",2*arb(3),-6)
            elif fault == "conjugate":
                observed = acb.dft([0,1,0,0])[1]
                audit.check("DFT wrong direction",observed.imag,1)
            elif fault == "nan":
                audit.check("nonfinite",arb("nan"),0)
            else:
                audit.check("width guard",arb(0,20),0)


def test_scalar_and_interval_batches():
    with ctx.workprec(384):
        audit = checks.Audit()
        checks.scalar_checks(audit)
        checks.matrix_intervals(audit)
        assert audit.count["interval-matrix"] == 36**2
        assert audit.count["multiply"] == 17**2


def test_polynomial_batches():
    with ctx.workprec(448):
        audit = checks.Audit()
        checks.polynomial_checks(audit,raw.profile())
        checks.nonlocal_checks(audit,raw.profile())
        assert audit.count["dense-product"] == 4097
        assert audit.count["Hardy-coefficient"] == 4*193


def test_pinned_coverage_and_code():
    here = Path(__file__).resolve().parent
    record = json.loads((here/"certificate.json").read_bytes())
    for name,digest in record["source_sha256"].items():
        assert sha256((here/name).read_bytes()).hexdigest() == digest
    c = record["inclusions_per_precision"]
    assert c["radial-sum"] == 9*900
    assert c["ray-sin"] == c["ray-cos"] == 9*450
    assert c["finite-field-2"] == c["finite-field-4"] == 9
    assert c["trial-interpolation"] == 2*(768+1024)
    assert record["precision_bits"] == [384,416,448]
    assert record["total_inclusions"] == 3*sum(c.values())
