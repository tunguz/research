"""Independent scalar, projection and adversarial tensor controls."""
from fractions import Fraction as Q
from pathlib import Path
import json
import pytest
import sympy as sy
import echo as e
import tensors as t
from verify_geometry import run


def raw(i=3,m=1,n=0,z='0,7'):
    rows=['mu_MultiField','DyadicQ','TwoExp -650','coeff 17','MultiField','num_comp 4']
    for j in range(4):
        rows.extend(['Field','TwoExp -650','off_m 0','off_n 0','num_m 2','num_n 3'])
        def row(k):
            return '('+','.join('('+(z if (i,m,n)==(j,k,u) else '0,0')+')'for u in range(3))+')'
        rows.append('('+row(0)+','+row(1)+')')
    return ('\n'.join(rows)+'\n').encode()


def test_parser():
    mu,v=e.fields(raw(),(2,3))
    assert mu==Q(17,2**650) and v==[{}, {}, {}, {(1,0):(0,7)}]
    for data in [raw()[:-1],raw()+b'0',raw().replace(b'off_n 0',b'off_n 1'),
                 raw(z='5,7'),raw(m=0,z='1,0'),raw(i=1,m=0),raw(i=0,m=0,z='1,0'),
                 raw(i=1),raw(z='0,+7')]:
        with pytest.raises(ValueError):
            e.fields(data,(2,3))
    with pytest.raises(ValueError):
        e.compute(raw())


def test_weights():
    v={(m,n):((n+5)**2,2*m-n) for m in range(6) for n in range(11)}
    total=Q(0)
    for m in range(-5,6):
        for n in range(-10,11):
            x,y=v[abs(m),abs(n)]
            total+=(abs(x)+abs(y))*e.ALPHA**abs(m)*e.BETA**abs(n)
    assert e.mass(v,(6,11))==total/e.SCALE


def test_pi_exp():
    a,b=e.pi_pair()
    # A second exact alternating formula, atan(1/2)+atan(1/3)=pi/4.
    x,y=e.atan_inv(2,230)
    u,v=e.atan_inv(3,180)
    assert a<4*(x+u)<4*(y+v)<b
    for q in [Q(0),Q(2,3),Q(111,10)]:
        lo,hi=e.exp_pair(q)
        r,s=e.exp_pair(q/2,180)
        assert lo<=s*s and hi>=r*r and hi-lo<Q('1e-68')


def test_rational_rotation():
    vec=[(19,-5),(-7,22),(17,9),(3,-2)]
    for a,b,d in [(0,1,1),(3,4,5),(-4,3,5),(5,-12,13)]:
        exact=sum((x+sy.I*y)*((a+sy.I*b)/d)**j for j,(x,y) in enumerate(vec))
        z=e.rotation(vec,a,b,d)
        assert abs(sy.re(exact)-z)<2*len(vec)
    bounds=e.circle([(0,0),(3*e.SCALE,4*e.SCALE)],64)
    assert Q('-5.001')<bounds[0]<=-5 and 5<=bounds[1]<Q('5.001')


@pytest.mark.parametrize('wrong',[-1,0,2])
def test_broken_commutator(wrong):
    with pytest.raises(ArithmeticError):
        t.compatibility(t.Proof().zero,mixed=wrong)


def test_broken_bondi_normalization():
    with pytest.raises(ArithmeticError):
        t.bondi(t.Proof().zero,factor=2)


def test_real_input():
    report=run()
    assert len(report['symbolic_equalities'])==81
    assert report==json.loads((Path(__file__).parent/'certificate.json').read_bytes())
    for key in ['nu','T','rho','gauge','full_period']:
        a,b=map(Q,report[key])
        assert 0<b-a<Q('1e-81')
