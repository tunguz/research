"""Independent examples, failure cases and secondary checks for the RT edge."""
import gzip
import json
import sys
from fractions import Fraction as F
from pathlib import Path
import pytest
from flint import arb as R, ctx
sys.path.insert(0,str(Path(__file__).resolve().parent))
import edge
from edge import face


@pytest.fixture(autouse=True)
def precision():
    with ctx.workprec(384):
        yield


def test_unusual_derivative_sign():
    # c=v=1/(2 nu), transverse derivatives zero, constant optical clock.
    nu=R(1)/2
    Q,q,k,_=face.geometry(nu,R(0),R(1),R(1),R(0),R(0),R(0))
    assert k==0 and q.overlaps(-R(2).sqrt()/3)
    # J=3, J'=-10, n=-1/(sqrt(2)*(3/2)), n_y=-(7/9)n.
    assert Q.overlaps(q*11/9)


def test_angular_grid_reversal():
    c=face.C(1,2)
    for parity in (0,1):
        x=face.axis.samples([c,2*c],parity,8,R(0))
        for k,v in enumerate(x):
            angle=R.pi()*k/4
            z=(c*face.C(0,angle*parity/2).exp()*(1+2*face.C(0,angle).exp())).real
            assert v.overlaps(z)


def test_exact_radial_signs():
    raw={(2,0,2):(face.phase.DEN,0),(4,1,1):(face.phase.DEN,0)}
    d=face.traces(raw,R(1),R(0))
    # 2*T_2((x-1)/(1+x))=2 - 16x + 32x^2+...
    assert d['c'][0]==2 and d['cx'][0]==-16 and d['cxx'][0]==64
    assert d['v'][0]==-4 and d['vx'][0]==face.C(8,2)


def test_proposal_parity():
    raw=json.loads(gzip.decompress(face.REF.read_bytes()))
    c=face.trial(raw)
    assert tuple(c)==('Q','q','k','a')
    raw[1][4][0]=1
    with pytest.raises(ArithmeticError,match='parity'):
        face.trial(raw)


def test_contact_keeps_both_sides():
    # Narrow cell crossing k=.47. It must satisfy the stronger upper strip.
    cell=(R('.180'),R('.10'),R('.470 +/- .00001'))
    with pytest.raises(ArithmeticError,match='strip 1'):
        face.strips([cell],R(0),R(0),R(0))
    cell=(R('.177'),R('.130'),cell[2])
    y=face.strips([cell],R(0),R(0),R(0))
    assert y['rows'][0][0]==1 and y['rows'][1][0]==1
    with pytest.raises(ArithmeticError):
        face.strips([cell],R('.002'),R(0),R(0))


def test_oversampling_loss():
    a=R(1)/40
    with pytest.raises(ArithmeticError,match='undersampled'):
        face.tail(a,1,100,4600)
    tol,loss=face.tail(a,4,32768,4600)
    assert tol<R('1e-20') and loss<R('.025')


def test_taper_requires_signed_cancellation():
    t=json.loads((edge.HERE/'edge.json').read_text())['turn']
    f,fy,q,k=(R(t[i][0]) for i in ('f','fy','q','k'))
    assert F(edge.taper(f,fy,q,k)['mass'])<F('.1522')
    with pytest.raises(ArithmeticError,match='taper match'):
        edge.taper(f,-fy,q,k)


def test_critical_requires_small_mass():
    with pytest.raises(ArithmeticError):
        edge.critical('.2',{'interior':'1.404'})
    with pytest.raises(ArithmeticError):
        edge.critical('.1522',{'interior':'1.403'})


def test_face_alternate_oversampling():
    raw=face.phase.read()
    nu,T,phi=face.phase.run(raw)
    rows=face.traces(raw,nu,phi)
    with ctx.workprec(192):
        summary=face.verify(rows,nu,T,49152,5100)
    for x in summary['mismatch'].values():
        assert 0<F(x)<F('2e-14')
