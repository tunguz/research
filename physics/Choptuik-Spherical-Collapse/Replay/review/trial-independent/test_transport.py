"""Check the unsigned propagation and the final joins with independent arithmetic."""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import numpy as np
import pytest
from flint import arb, ctx

import boxes
import normalization
import transport as t
import verify
from chart import Band


HERE = Path(__file__).resolve().parent


def load(name):
    return json.loads((HERE/name).read_bytes())


def test_coefficients_against_rationals():
    N = 32
    table = boxes.table(N)
    for i in range(N+1):
        x = Q(2*i-N,N)
        a,b = Q(1),x
        for j, sample in enumerate(table[i]):
            assert int(sample) <= boxes.SAMPLE*a < int(sample)+1
            a,b = b,2*x*b-a
    # Shifted Chebyshev series for 3 T1 + 5 T2 - 4 T3.
    assert boxes.diff([0,3,5,-4]) == [-18,40,-48,0]


def test_moment_endpoint_inclusion():
    n = 32
    mesh = t.Mesh(n)
    values = [((i+2)**3 % 31)*(1 << 181) for i in range(n)]
    for j in (0,1,2):
        result = mesh.avg(j,t.vector(values))
        for i in range(n):
            endpoints = []
            for offset in (0,Q(1,5),Q(4,5),1):
                b = i+offset
                avg = sum(values[a]*(min(b,a+1)**(j+1)-a**(j+1))
                          for a in range(i+1))
                avg = Q(avg,(j+1)*b**(j+1)) if b else Q(values[0],j+1)
                endpoints.append(avg)
                assert type(result[i]) is int and avg <= result[i]
            assert result[i] < max(endpoints)+1


def test_all_characteristic_origins():
    with ctx.workprec(160):
        for n in (32,512,1024):
            mesh = t.Mesh(n)
            decay = (-arb(1)/250).exp()
            for i in range(n):
                lower = n - (n-i)*decay
                upper = n - (n-1-i)*decay
                assert lower >= int(mesh.end[i]) and upper <= int(mesh.last[i])+1
                for endpoint in (False, True):
                    a = mesh.end if endpoint else mesh.start
                    assert a[i] <= mesh.last[i] < n
            x = t.vector([(j*177+395)%239 for j in range(n)])
            for endpoint in (True,False):
                a = mesh.end if endpoint else mesh.start
                assert all(v==max(x[a[i]:mesh.last[i]+1])
                           for i,v in enumerate(mesh.cover(x,endpoint)))


def test_rounding_primitive():
    v = t.vector([0,1,t.S//1000,t.S,2*t.S,6*t.S])
    with ctx.workprec(384):
        for x,q in zip(v,t.exp_upper(v),strict=True):
            assert (arb(x)/t.S).exp() <= arb(q)/t.S
    for a in v:
        for b in v:
            assert (t.mul(a,b)-1)*t.S < a*b <= t.mul(a,b)*t.S
            if b:
                assert (t.div(a,b)-1)*b < a*t.S <= t.div(a,b)*b


def test_fresh_slab_and_first_contact():
    record = load('defects.json')
    src = record['slabs'][0]
    mesh = t.Mesh(1024)
    fields = boxes.enclose(0,1024,src['hashes'])
    slab = t.Slab(mesh,fields,src,record['scale'])
    initial,M = t.launch_values()
    z,m,Z,M = slab.jump(t.vector([0]*1024),t.vector([initial]*1024),0,M)
    swept = t.vector([mesh.cover(z),mesh.cover(m)])
    trial = swept
    for step in range(10):
        dz,dm,pairs = slab.evaluate(*trial)
        assert all(type(x) is int for a in (dz,dm,slab.a,slab.b) for x in a)
        need = swept+t.ceil(t.vector([mesh.cover(dz),mesh.cover(dm)]),250)
        if step==0:
            assert np.all(need>trial)
        if np.all(need<trial):
            break
        trial = need+t.ceil(need,2000)+1
    else:
        pytest.fail('inclusion')
    Z,M,Vy = slab.derivatives(pairs,Z,M)
    first = load('transport.json')['slabs'][0]
    assert first['unscaled']==[t.WEIGHT*x for x in (max(pairs[0].e),max(trial[1]),Vy,M)]
    with pytest.raises(ValueError,match='reciprocal'):
        slab.evaluate(t.vector([t.S-1]*1024),trial[1])


def test_saved_calculation():
    actual = load('certificate.json')
    for name, expected in actual['sha256'].items():
        if name != 'proposal_list':
            assert hashlib.sha256((HERE/name).read_bytes()).hexdigest()==expected
    traj, chart = load('transport.json'), load('chart.json')
    partial = verify.combine(chart,(HERE/'defects.json').read_bytes(),traj)
    assert all(actual[k]==v for k,v in partial.items())
    total = Q(actual['total_exact_upper_fraction'])
    assert total < Q(actual['total_up']) < Q('6.104e-16')
    assert Q(verify.LIMIT)-total >= Q(actual['clearance_down']) > Q('1.028e-17')
    # A separately rounded table still fits.
    assert (Q('6.093e-16') + sum(Q(row['cost_up']) for row in actual['terms'].values())
            < Q(verify.LIMIT))


@pytest.mark.parametrize('change,reason',[
    ('launch','launch bound'), ('swapped','proposal mismatch'), ('limit','trial inequality'),
    ('slack','strict inclusion'), ('row','coverage'), ('smaller','defect table changed'),
    ('clock','terminal slab'), ('order','gain order')])
def test_failed_joins(change,reason):
    t0,c0 = load('transport.json'),load('chart.json')
    d = (HERE/'defects.json').read_bytes()
    if change=='launch':
        c0['launch_tangent']='1e-23'
    elif change=='swapped':
        c0['input_sha256']['1/128']=c0['input_sha256']['-1/128']
    elif change=='limit':
        t0['slabs'][-1]['unscaled'][3]*=100
    elif change=='slack':
        t0['slabs'][64]['strict_slack']=0
    elif change=='row':
        t0['slabs'].pop()
    elif change=='clock':
        c0['abs_normalized_time']='1'
    elif change=='order':
        t0['order'].reverse()
    elif change=='smaller':
        a=json.loads(d)
        a['slabs'][128]['tangent']['M']=0
        d=json.dumps(a).encode()
    with pytest.raises(ValueError,match=reason):
        verify.combine(c0,d,t0)


def test_legendre_anchor_sanity():
    with ctx.workprec(320):
        d = json.loads((HERE/'anchor.json').read_bytes())
        a,p = normalization.polynomial_anchor(d)
        assert (a*a + (p*p).integral().val(1)).contains(1)
        # Ell(1 + x) = (d_0 + d_1)/norm(d).
        assert (a+p.integral().val(1)).overlaps((d[0]+d[1])/arb(sum(x*x for x in d)).sqrt())
        with pytest.raises(ArithmeticError,match='trial normalization'):
            normalization.check(Band(1),Band(0),d)
