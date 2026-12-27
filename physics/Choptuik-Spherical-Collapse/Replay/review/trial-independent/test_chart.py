"""Independent chart tests. Input files are the defining mode, RT and ten raw packets."""
from fractions import Fraction as Q
import json
from pathlib import Path

from flint import arb, ctx
import pytest

import chart as c


def test_decimal_ceilings():
    with ctx.workprec(320):
        for x in [arb(0), arb(2)**(-140), arb.pi(), (arb(13)/3)**500, arb(0, 1)/19]:
            a, b = map(int, x.abs_upper().man_exp())
            value = a*Q(2)**b
            rounded = Q(c.ub(x))
            assert value <= rounded <= value * (1 + Q(1, 10**20))


def test_polynomial_arithmetic():
    with ctx.workprec(384):
        coeffs = list(map(arb, [3, -4, 2, 0, -5]))
        # Direct formulas in t=2x-1. Includes both endpoints of the DCT.
        for n in (4, 8, 13, 32):
            v = c.samples(coeffs, n)
            for j in range(n + 1):
                t = (arb(j)/n).cos_pi()
                assert v[j].overlaps(3-4*t+2*(2*t*t-1)-5*(8*t**4-8*t*t+1))
            reconstructed = c.dct(v)
            for a,b in zip(reconstructed, coeffs+[arb(0)]*(n-4)):
                assert a.contains(b) and a.rad() < arb(2)**-300
        dx = c.diff(coeffs)
        for t, value in zip([1, 0, -1], c.samples(dx,4)[::2]):
            assert value.contains(2*(-4+8*t-5*(32*t**3-16*t)))
        assert c.norm1([a-b for a,b in zip(coeffs[1:],c.primitive(dx)[1:])]) < arb(2)**-280


def test_omitted_products_and_nonlocal_error():
    with ctx.workprec(384):
        f = c.Band([arb(0)]*c.DEG + [arb(1)])
        # T_DEG^2 has dropped mass 1/2. The resulting interval must
        # contain both 0 and 1 even though only the mean survives.
        square = f*f
        assert square.val(0).contains(0) and square.val(0).contains(1)
        assert square.integral().val(1).contains(arb(1)/2 - (arb(1)/2)/(4*c.DEG**2-1))
        unidentified = c.Band(0).wider(arb(1))
        # The error could be 1-2x. Integrating it as an uncertain constant
        # coefficient of an otherwise fixed polynomial would be unjustified.
        assert unidentified.mean(2).val(1).contains(-arb(1)/3)
        assert unidentified.mean(2).val(0).contains(arb(1)/6)


def test_exact_primitives_and_nonlinear_operations():
    with ctx.workprec(384):
        x = c.Band([arb(1)/2, arb(1)/2])
        q = (1-x)*(1-x)*(1-x)
        for k in [0, 2, 3]:
            assert ((k+4)*q.mean(k)-q).norm() < arb(2)**-255
        z = c.Band(0)
        # h(x) = 2 + x^2, ||h||_H^2 = 16/3
        assert abs(c.B(2+x*x,2*x)**2-arb(16)/3) < arb(2)**-300
        assert abs(c.B(z,1-x)**2-arb(1)/3) < arb(2)**-300
        inv = (1+x).inv()
        assert (inv*(1+x)-1).norm() < arb(2)**-300
        exp = x.exp()
        assert (exp*exp-(2*x).exp()).norm() < arb(2)**-260
        assert exp.val(1).contains(arb(1).exp())
        with pytest.raises(ArithmeticError):
            x.inv()
        with pytest.raises(ArithmeticError):
            c.derivative_check(2+x*x, x)


def test_amplitude_and_time_stencil():
    with ctx.workprec(384):
        # At amplitude a = k*2^-27 use coefficients of (1+a+a^2+a^3+a^4)*(1-t+t^2).
        rows = []
        for k in range(-2, 3):
            num = sum(k**j*(1 << (164-27*j)) for j in range(5))
            rows.append([[[num], [-num], [num]] + [[0]]*21])
        for tangent in [False, True]:
            for t in [arb(-1), arb(3)/5, arb(1)]:
                assert c.extract(rows,0,t,tangent)[0].overlaps(1-t+t*t)


def check_reference_at_half(raw, nu, phi, fields):
    # At x=1/2 the radial argument is exactly -1/3. Sum *all* radial
    # coefficients by integer arithmetic before applying Fourier weights.
    degree = 1349
    p = [1, -1]
    for j in range(2,degree+1):
        p.append(-2*p[j-1]-9*p[j-2])
    weights = [a * 3**(degree-j) * (1 if j == 0 else 2)
               for j,a in enumerate(p)]
    time = (phi - (arb(3)/2).log()/nu)/2
    grouped = {}
    for (f,m,j),(a,b) in raw.items():
        if f:
            re,im = grouped.get((f,m),(0,0))
            grouped[f,m] = re+a*weights[j], im+b*weights[j]
    for f in (2,4):
        direct = arb(0)
        for m in range(450):
            re,im = grouped.get((f,m),(0,0))
            direct += (1 if m == 0 else 2)*(re*(m*time).cos()-im*(m*time).sin())
        direct /= 3**degree * (1 << 650)
        c0 = fields[f][0].coeffs()
        at_half = sum(v*(-1)**j for j,v in enumerate(c0[::2]))
        assert at_half.contains(direct)
        assert at_half.rad() < arb('1e-65')


@pytest.fixture(scope="module")
def inputs():
    with ctx.workprec(416):
        raw = c.phase.read()
        nu, T, phi = c.phase.run(raw)
        fields = c.pullback(raw,nu,phi)
        check_reference_at_half(raw,nu,phi,fields)
        # Check the true scalar axis and clock orientation in this chart.
        assert fields[4][0].val(1).contains(0)
        assert fields[4][1].val(1) > 0
        y = c.chart(fields,nu)
        Y,J,j1,w,wx,wy,wyx,C,Cx = y
        assert Y.val(0).contains(1) and Y.val(1).contains(0)
        assert J.lower() > arb('0.41')
        # One-sided pricing at the nearest angular sample is sufficient
        # for production. Independently refine with linear interpolation.
        p, e = J.split()
        values = c.samples(p, 16384)
        curvature = sum(i*i*abs(v) for i,v in enumerate(p))
        floor = min(v.lower() for v in values) - e - curvature*(arb.pi()/16384)**2/8
        assert floor > arb('0.41057')
        for f,df in [(Y,-J), (J,j1), (w,wx), (wy,wyx), (C,Cx)]:
            c.derivative_check(f,df)
        digests = {}
        D,Dx,fees = c.launch(c.read_slab(c.SLABS,0,digests), json.loads(c.MODE.read_bytes()),y)
        terminal = c.read_slab(c.SLABS,128,digests)
        return (terminal,T,nu,y,D,Dx),fees,digests


def test_live_bounds_at_higher_precision(inputs):
    with ctx.workprec(416):
        args,fees,digests = inputs
        record = json.loads(Path(__file__).with_name('chart.json').read_bytes())
        assert all(record['input_sha256'][k]==v for k,v in digests.items())
        prices = c.terminal(*args)
        assert fees['launch_base'] < arb('1.168e-35')
        assert fees['launch_base_y'] < arb('2.713e-32')
        assert fees['launch_tangent'] < arb('1.111e-28')
        assert fees['launch_tangent_y'] < arb('1.585e-25')
        assert fees['D'] < 1+arb('3e-20')
        assert prices['nominal'] < arb('6.093e-16')
        assert prices['gain_V_combined'] < arb('354.247') < prices['gain_V']
        assert prices['gain_U'] < arb('15.599')
        assert prices['gain_V_eta'] < arb('14.146')
        assert prices['gain_U_eta'] < arb('6.741')
        for key,val in dict(fees,**prices).items():
            # Decimal agreement is a reproducibility test only.
            assert abs(val/arb(record[key])-1) < arb('1e-16')


def test_reverse_sign_in_terminal_response(inputs, monkeypatch):
    # A wrong sign breaks the cancellation already at the anchor.
    with ctx.workprec(416):
        args,_,_ = inputs
        original = c.B
        anchors = []
        def record(f,g):
            anchors.append(f.val(0))
            return original(f,g)
        monkeypatch.setattr(c,'B',record)
        for j in range(4):
            anchors.clear()
            signs = [-1 if i==j else 1 for i in range(4)]
            c.terminal(*args, signs=signs)
            assert anchors[0].abs_lower() > 1
