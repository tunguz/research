"""Independent identities and failure tests for the Stage 3 axial check."""
import json
from fractions import Fraction as Q
import pytest
from flint import arb as R, acb as C, ctx
import axis as a


@pytest.fixture(autouse=True)
def precision():
    with ctx.workprec(384):
        yield


def test_moments_from_direct_polynomial_division():
    # T_j(z)=1+(1-z)r(z). Integrate r on [-1,0] as a rational number.
    prev,v=[],[1]
    for moment in a.moment_table(180):
        acc=0
        val=Q(0)
        for i,c in enumerate(v):
            acc+=c-int(i==0)
            val+=Q((-1)**i*acc,i+1)
        assert not acc
        assert moment.overlaps(R(2).log()+R(val.numerator)/val.denominator)
        prev,v=v,[0,1] if not prev else [
            2*(v[j-1] if j else 0)-(prev[j] if j<len(prev) else 0)
            for j in range(len(v)+1)]


def test_ray_endpoints_distinguished():
    raw={(2,0,1):(1,0),(2,2,0):(0,-3),(4,1,0):(1,2),(4,1,3):(1,0),(4,1,2):(1,3)}
    v=a.raw_rows(raw)
    assert v['cone'][0]==[2,0] and v['outer'][0]==[-2,0]
    assert v['axis'][0]==[0,0] and v['axis'][1]==[0,-6]
    assert v['A'][0]==[-2,-8] and v['Az'][0]==[-12,0] and v['Azz'][0]==[16,48]


@pytest.mark.parametrize('odd',[0,1])
def test_fourier_cells_contain_all_three_landmarks(odd):
    row=[C(0),C(2,1),C(0),C(-1,-2)]
    n=128
    for order in (0,1):
        cells=a.cells(row,odd,n,R(0),order)
        for k,v in enumerate(cells):
            for l in (0,1,2):
                t=(2*k+l)*R.pi()/n
                val=sum((z*C(0,R(2*j+odd)/2)**order*C(0,t*(2*j+odd)/2).exp()).real
                        for j,z in enumerate(row) if j)
                assert v.contains(val)
    with pytest.raises(ArithmeticError):
        a.samples(row,odd,len(row),R(0))


def test_clock_antiderivative_and_bad_orientation():
    nu=R(2)
    c=[C(1),C(0,R(1)/3)]
    T=2*R.pi()
    edges=a.clock_edges(c,nu,64,T)
    for j,actual in enumerate(edges):
        t=2*R.pi()*j/64
        assert actual.overlaps(t+(1-t.cos())/3)
    with pytest.raises(ArithmeticError):
        a.clock_edges([C(10)],nu,64,T)


def test_trial_jets_exact_and_bad_degree():
    data=dict(denominator=1<<160,n_chebyshev=[0,0,1<<160]+[0]*190)
    value,slope=a.trial_jets(data)
    assert value==2 and slope==-24
    data['n_chebyshev'].pop()
    with pytest.raises(ArithmeticError):
        a.trial_jets(data)


def test_outward_rounding_for_both_signs():
    for n in (1,-1,15,-15,0):
        assert Q(a.lower(R(n)/7,6))<=Q(n,7)<=Q(a.upper(R(n)/7,6))


def test_alternative_mesh_and_section_signs():
    out=a.run(n=49152)
    d=json.loads((a.HERE/'axis.json').read_bytes())
    assert d['jets']==out['jets'] and d['collar']==out['collar']
    assert Q(d['windows']['arrival'])>Q('15.59984')
    assert Q(d['windows']['interior'])>Q('1.404389')
    assert Q('-.027775618312')<Q(out['jets']['ca'][0])<Q(out['jets']['ca'][1])<Q('-.027775618311')
    assert Q('-.013371264772')<Q(out['jets']['cb'][0])<Q(out['jets']['cb'][1])<Q('-.013371264771')
