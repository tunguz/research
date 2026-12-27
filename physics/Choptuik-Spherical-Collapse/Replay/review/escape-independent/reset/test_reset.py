"""Small exact controls for the terminal substitution and transfer."""
import pytest
from flint import arb_poly as P
from templates import R,Q,ctx,ball,read,HERE,diff,primitive,cardinal,decimal
from bounds import angles,weight,response
from composition import laurent_compose,collapse
import handoff


def test_grid_and_scaling():
    with ctx.workprec(120):
        for node in range(129):
            x=R(node)/128
            assert weight(x)>R(1)/41
        assert weight(R('.5 +/- .5'))>R(1)/41
        for x in [Q(3,7),Q(-11,13),Q(0),Q(12222,7)]:
            assert Q(decimal(ball(x),16,True))<=x<=Q(decimal(ball(x),16))
        c=list(map(R,[1,4,-2,3,0,-1]))
        a=primitive(c)
        assert sum((-1)**i*v for i,v in enumerate(a)).contains(0)
        assert all((x-y).contains(0) for x,y in zip(c,diff(a),strict=True))
        boxes=angles(c,31)
        for j,I in enumerate(boxes):
            y=-(R(2*j+1)/62).cos_pi()
            assert I.contains(sum(v*y.chebyshev_t(k) for k,v in enumerate(c)))


@pytest.mark.parametrize('h,n',[(Q(1,4),4),(Q(1,8192),2)])
def test_power_coordinates(h,n):
    nodes=[j*h for j in range(-n,n+1)]
    polynomials=cardinal(nodes)
    for k in range(len(nodes)):
        for i,col in enumerate(zip(*polynomials,strict=True)):
            assert sum(w*x**k for w,x in zip(col,nodes,strict=True))==int(i==k)


def test_amplitude_valuation():
    with ctx.workprec(160):
        # Direct oracle at real radial arguments. The high parameter
        # coefficients amplify even a tiny error in the target coefficient.
        n=6
        X=[[R(0),R(1)],[R('1.25'),R('.125')],[R('.268')]]+[[R(0)]]*(n-3)
        G=[[R(0)]*9+[R(1)/7],[R(0)]*8+[R(1)/5]]
        vals,cost=laurent_compose(X,G,degree=5,bits=13)
        for z in [R(1),R(-1),R(1)/3]:
            def at(c):return sum(v*z.chebyshev_t(i) for i,v in enumerate(c))
            x=P([at(v) for v in X])
            T=[P([1]),x]
            for i in range(2,10):
                T.append(2*x*T[-1]-T[-2])
            target=T[9]*(R(1)/7)+T[8].left_shift(1)*(R(1)/5)
            for j,p in enumerate(vals):
                got=at(collapse(p,5))
                assert (got+R(0,cost[j].upper())).contains(target[j])


def test_quantized_zero():
    with ctx.workprec(120):
        # Isolate the target fee in order two. T_2(3s)=-1+18s^2.
        X=[[R(0)],[R(3)],[R(0)]]
        G=[[R(0),R(0),R(1)/2**18]]
        vals,cost=laurent_compose(X,G,degree=3,bits=12)
        assert len(vals[2])==0 and cost[2]>=R(18)/2**18


def test_full_cells_and_signs():
    # Both touching integral cells contribute at each internal point.
    y=list(map(R,[0,'.5',1]))
    terms=[tuple(map(R,[1,1,1,0,1,1,0,0]))]*2
    assert response(y,terms)==R('2.5')
    with pytest.raises(ArithmeticError):
        response(y,terms,[[R(-1)],[R(2)]])
    with pytest.raises(ArithmeticError):
        handoff.column({'v':[['-1'],['2']]},'v')


def test_predecessor_guard():
    p=read(HERE/'proposal.json')
    handoff.premises(p)
    pts=handoff.launch_points()
    assert len(pts['positive'])==47 and len(pts['negative'])==14
    v=24*handoff.STEP
    bad={name:'0' for name in handoff.GRAPH_FIELDS}
    cols=dict(path=bad,terminal=bad,gain=bad,guard='1e-10',d='2e-25')
    with pytest.raises(ArithmeticError,match='predecessor path'):
        handoff.estimate(v,p['graph'],dict(cols,path=dict(bad,constant='1e-10')))
    with pytest.raises(ArithmeticError,match='predecessor domain'):
        handoff.estimate(v*100**5,p['graph'],cols)


def test_forcing_offset_and_budget_replay():
    table=dict(gain=dict(constant='0',normalized='0',forcing='1',input='0'),d='2e-25')
    assert handoff.cost(table,'gain',Q(0),Q(0))==Q('2e-25')
    cols=read(HERE/'transfer.json')['columns']
    actual,_=handoff.groups(read(HERE/'proposal.json'),cols)
    for folder in [HERE/'groups.json',HERE.parent/'flow/launches.json']:
        budgets=read(folder)
        for name,charges in actual.items():
            assert max(Q(x)/Q(y) for x,y in zip(charges,budgets[name],strict=True))<Q('.77')
