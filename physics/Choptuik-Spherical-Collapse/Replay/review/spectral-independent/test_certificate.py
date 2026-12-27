"""Receipt consistency checks. These do not replace the interval calculations."""
import json
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import pytest
import rational
import close
from flint import ctx,arb

HERE=Path(__file__).resolve().parent

def test_integer_count_and_proof_obligations():
    rational.main()


def test_corrupt_count():
    d=json.loads((HERE/'finite.json').read_bytes())['inner']
    p=d['model_1024'][:]
    p[0]=p[-1]
    with pytest.raises(ArithmeticError,match='strict elimination'):
        rational.count(p)
    with pytest.raises(ArithmeticError,match='homotopy'):
        rational.contour(dict(d,det_change='100'),Q(1),[])


def test_multiplier_join():
    with ctx.workprec(192):
        d=json.loads((HERE/'certificate.json').read_bytes())
        a=d['forward']['columns']
        with pytest.raises(ValueError,match='dominant-line budget'):
            close.dominant(a,arb('7e-15'),arb(d['T'][0]))
        worse=[a[0],a[1],['.9','6.1']]
        with pytest.raises(ValueError,match='improved power rate'):
            close.dominant(worse,arb('6.104e-16'),arb(d['T'][0]))


def test_fresh_build_matches_recorded_sources():
    record=json.loads((HERE/'receipt.json').read_bytes())
    for name,h in record['code_and_inputs'].items():
        path=HERE.parents[1]/name
        with path.open('rb') as f:
            assert hashlib.file_digest(f,'sha256').hexdigest()==h
    assert hashlib.sha256((HERE/'certificate.json').read_bytes()).hexdigest()==record['result_sha256']
    trial=json.loads((HERE.parent/'trial-independent/certificate.json').read_bytes())
    assert record['trial_proposals']==trial['sha256']['proposal_list']
