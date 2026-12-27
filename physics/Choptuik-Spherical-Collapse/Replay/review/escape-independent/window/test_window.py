"""Exact examples, adverse inputs and a second angular mesh."""
from pathlib import Path
from fractions import Fraction as Q
import sys
import json
import pytest
from flint import arb as R,ctx
sys.path.insert(0,str(Path(__file__).resolve().parent))
import close_window as cw
import transfer as tr
import profiles as p


@pytest.fixture(autouse=True)
def precision():
    with ctx.workprec(180):
        yield


def test_signed_integer_stencils():
    # Distinguish cubic orientation even when sampled around a large constant.
    raw=[[[[2**164+2**110*7*i*i-2**83*5*i**3+2**56*11*i**4]]] for i in range(-2,3)]
    for k,v in enumerate((7,-5,11),2):
        assert tr.high(raw,0,R(1),k)[0]==v


def test_weight_hits_internal_minimum():
    vals=[1000]*129
    vals[1]=401
    val=p.weight(R(0).union(R(1)/64),vals)
    assert val.overlaps(R('0.0401'))
    assert p.weight(R(1),vals).overlaps(R('.1'))


def test_angular_chord_contains_extremum():
    # T_3 hits its minimum between nodes at angle pi/3.
    row=p.angles(p.ch.Band([R(0)]*3+[R(1)]),1024)
    assert row[0][341]>-1 and row[0][342]>-1
    assert p.cell(row,341).contains(-1)


def test_prefix_hull_all_partial_cells():
    acc=tr.Prefix()
    acc.step(R(0))
    assert acc.mean('a',R(3),2)==1
    acc.step(R(1)/2)
    cell=acc.mean('a',R(-3),2)
    assert cell.contains(-R(3)/4) and cell.contains(R(1))
    assert acc.a['a']==-R(3)/4


def test_zero_momentum_time_derivatives():
    # At vacuum the tangent momentum is transported with damping one.
    acc=tr.Prefix()
    acc.axis=(R(1),R(0),R(0))
    row=list(map(R,[1,0,0,0,0,0,0,0,0,1,0,0]))
    L,M,K,*_=tr.variations(R('.5 +/- .5'),R(0),R(1),row,acc)
    assert L==K==(1,0,0,0,0,0)
    assert M==(0,1,0,0,-1,0)


def test_guard_fails_on_operator_inflation():
    spec,t=[json.loads(x.read_bytes()) for x in (cw.SPECTRAL,cw.RETENTION)]
    spec['forward']['operator_norm']='2010'
    with pytest.raises(ArithmeticError,match='spectral inputs'):
        cw.spectral(spec,t)


def test_terminal_counts():
    with pytest.raises(ArithmeticError,match='terminal shape'):
        p.signed({},64,[[0]*1023,[1]*1024])
    with pytest.raises(ArithmeticError,match='gain sign'):
        p.signed({},64,[[0]*1024,[-1]*1024])


def test_recurrence_and_handoff():
    data=cw.run()
    assert json.dumps(data,indent=2)+'\n'==(cw.HERE/'certificate.json').read_text()
    for key in ('positive','negative'):
        section=data[key]
        assert sorted(section['resets'])==list(range(5,22))
        assert Q(section['seed'])<Q('.00734')
        assert Q(section['edges'][0]['Q'])<Q('1.61e-7')


def test_alternative_mesh():
    alt=tr.run(32768)
    assert Q(alt['price'])<110
    main=json.loads((cw.HERE/'transfer.json').read_text())
    for key in ('clock','lambda_interval','E'):
        a,b=map(Q,alt[key])
        x,y=map(Q,main[key])
        assert max(a,x)<min(b,y)
