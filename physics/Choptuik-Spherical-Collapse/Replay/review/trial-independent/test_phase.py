"""Checks of the independent phase arithmetic, including direct high-precision sums."""
from fractions import Fraction as Q
import json
from pathlib import Path

import pytest
from flint import arb, ctx

import phase


@pytest.fixture(scope="module")
def raw():
    return phase.read()


def exact(q):
    return arb(q.numerator) / q.denominator


def test_rational_constants():
    with ctx.workprec(640):
        for (lo, hi), value in zip(phase.constants(), (arb.pi(), arb(2).log())):
            assert exact(lo) < value < exact(hi)


def test_rational_powers():
    with ctx.workprec(640):
        scale = phase.GRID
        for q in [0, 1, scale//4, scale//3, 7*scale, 8*scale]:
            a, b = phase.exponential(q)
            x = arb(q)/(2*scale)
            assert abs(x.cos()*scale-a) + abs(x.sin()*scale-b) < 2**14
            modes = {449:(phase.DEN, -phase.DEN)}
            value, derivative = phase.trig_point(modes, q)
            s, c = (449*x).sin_cos()
            assert abs(exact(value)-(c+s))*scale < 2**25
            assert abs(exact(derivative)-449*(c-s)/2)*scale < 449*2**24
    with pytest.raises(ValueError):
        phase.exponential(8*scale + 1)


def test_reduction():
    sample = {(2,0,0): (7,0), (2,0,1): (1,0), (2,2,1):(3,5),
              (4,1,0):(0,2), (4,1,1):(100,100), (4,1,2):(1,-3),
              (4,3,4):(4,7)}
    assert phase.traces(sample) == ({1:(-4,16), 3:(16,28)}, {0:(9,0), 2:(12,20)})


def test_phase_and_adapter(raw):
    checks = phase.certify(raw)
    assert checks["clock_floor"] > 0
    assert checks["axis_derivative_upper"] < 0
    assert checks["post_bracket_upper"] < 0
    with ctx.workprec(448):
        scale, duration, turn = phase.run(raw)
        for key, x in zip(('nu', 'T', 'phi'), (scale, duration, turn)):
            lo, hi = checks[key]
            assert x.contains(exact(lo)) and x.contains(exact(hi))
            assert x.rad() < arb(2)**-270
        axis, _ = phase.traces(raw)
        # Evaluate each frequency by an independent Arb trigonometric call.
        lo, hi = checks["axis_turn"]
        for u, sign in ((lo-8*phase.EPS, 1), (hi+8*phase.EPS, -1)):
            val = arb(0)
            for m, (p, q) in axis.items():
                s, c = (exact(u)*m/2).sin_cos()
                val += p*c-q*s
            assert sign*val/phase.DEN > exact(phase.EPS)
    report = json.loads(Path(phase.__file__).with_suffix(".json").read_text())
    assert phase.display(checks) == report
    for key in ('nu','T','phi','axis_turn'):
        lo, hi = checks[key]
        a, b = map(Q, report[key])
        assert a <= lo < hi <= b


def test_wrong_bracket_rejected(raw):
    # Preserve parity, flip only the orientation of the entire scalar.
    changed = {k: (-a,-b) if k[0] == 4 else (a,b) for k,(a,b) in raw.items()}
    with pytest.raises(ValueError, match='non-degeneracy'):
        phase.certify(changed)


def test_input_identity(tmp_path):
    path = tmp_path / 'fake.dat'
    path.write_bytes(b'not the RT table')
    with pytest.raises(ValueError, match="identity"):
        phase.read(path)
