"""Fast unit checks and signed fault controls. No project path changes."""

import importlib.util
from pathlib import Path
from unittest.mock import patch

from flint import arb, ctx
import pytest


def module(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(name+'.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


r = module('rays')
c = module('control')


@pytest.mark.parametrize('m', [-123, -4, -3, 0, 1, 2, 17])
def test_signed_grid_ceiling(m):
    with ctx.workprec(320):
        v = arb((m, -226))
        assert r.upper_units(v) == -(-m // 4)
        assert r.box(v) == (m // 4, int(m % 4 != 0))
        a, e = r.box(v + arb(0, (7,-226)))
        assert 4*a - 4*e <= m-7 and m+7 <= 4*a + 4*e


def test_integer_power_caps():
    with ctx.workprec(320):
        for a,b in [(3,2),(131,100)]:
            for k,w in enumerate(r.ceil_powers(a,b,1350)):
                assert (w-1)*b**k < a**k <= w*b**k


def test_bad_ellipse():
    with ctx.workprec(320), pytest.raises(ValueError,match='RT ellipse'):
        r.budget(arb(1)/100,{})


def test_dct_including_aliases():
    with ctx.workprec(320), patch.object(r, 'N', 12):
        cmat = r.projection()
        for n in range(62):
            index = min(n % 24, 24 - n % 24)
            v = [(arb(j*n)/12).cos_pi() for j in range(13)]
            for k in range(13):
                p = sum(cmat[j,k]*a for j,a in enumerate(v))
                assert p.contains(int(k == index)) and p.rad() < arb((1,-300))


def test_full_synthesis_on_signed_fixture():
    with ctx.workprec(320), patch.multiple(r, K=8, N=12, M=4, R=3):
        # Multiplicities are already in these synthetic coefficients.
        rows = [[(2,0),(-1,0),(3,0)],[(5,-3),(6,5),(-7,1)]]
        fixture = {2: rows, 4: [rows[1],rows[0]]}
        fields = {k:[[(a << 650,b << 650) for a,b in row] for row in v] for k,v in fixture.items()}
        nu, phi = arb(3)/16, arb(4)/3
        mats = r.reconstruct(fields,nu,phi)
        for i in range(8):
            for h in range(13):
                x = (1+(arb(h)/12).cos_pi())/2
                angle = phi/2 + arb.pi()*i/8 - (1+x).log()/(2*nu)
                t = (x-1)/(x+1)
                for field in (2,4):
                    target = arb(0)
                    for j,row in enumerate(fixture[field]):
                        sine, cos = ((2*j+(field == 4))*angle).sin_cos()
                        for (a,b),poly in zip(row,[1,t,2*t*t-1]):
                            target += poly*(a*cos-b*sine)
                    observed = sum(mats[field][i,j]*(arb(j*h)/12).cos_pi() for j in range(13))
                    assert observed.overlaps(target) and observed.rad() < arb((1,-295))


def test_duplicated_sign_or_shift_would_fail():
    with ctx.workprec(320):
        a = [0]*769
        a[2] = 1 << 224
        weights = c.output_basis(0)
        true = [-arb(1),arb(0),arb(16),arb(0)]
        c.compare('ok',[a,[1]*4],weights,true,[0]*4)
        for shift in [2, -2]:
            a[1] = shift
            with pytest.raises(ValueError,match='order 1'):
                c.compare('bad',[a,[1]*4],weights,true,[0]*4)
        a[1], a[2] = 0,-a[2]
        with pytest.raises(ValueError,match='order 0'):
            c.compare('reversed',[a,[1]*4],weights,true,[0]*4)


def test_wrong_orientation_rejected():
    with ctx.workprec(320), patch.multiple(r, M=2,R=1):
        # Real part of (-1-i) exp(it/2) has positive slope at t=5/16.
        fields = {2:[[(0,0)]],4:[[(-1 << 650, -1 << 650)]]}
        with pytest.raises(ValueError,match='axis orientation'):
            r.phase(1 << 649, fields)
