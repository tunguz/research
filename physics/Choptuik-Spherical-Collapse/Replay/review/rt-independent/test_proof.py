"""Independent controls for the norm inequalities and certificate interfaces."""
import json,lzma
from fractions import Fraction as Q
import pytest
import verify as v

def test_pinned():
    data=v.assemble()
    assert data==json.loads((v.HERE/'certificate.json').read_bytes())
    costs=data['contraction']
    assert Q(costs['solution_over_radius'])<Q(1,128)
    assert Q(costs['lipschitz'])<Q('.00135') and Q(costs['image_over_radius'])<Q('.00803')
    assert Q(costs['sharp_final_defect'])<Q('.795')

def test_transport_closed_form():
    # Direct triangular inversion against each single real input.
    q=Q(129,160)
    for h in [1,2]:
        for k in range(h-1,25,h):
            for m in [0,1,2,17,100]:
                x=y=cost=Q(0)
                for i in range(k,-1,-h):
                    d=v.MU*(i+1); b=Q(m,2)
                    t=int(i==k)-x
                    a=(d*t-b*y)/(d*d+b*b)
                    c=(-b*t-d*y)/(d*d+b*b)
                    x+=v.MU*2*i*a
                    y+=v.MU*2*i*c
                    cost+=(abs(a)+abs(c))*q**(k-i)
                assert cost<v.transport()

@pytest.mark.parametrize('key',['coefficients','map','division','output','inputs','outer','lower','error'])
def test_reject(key):
    tag='sharp'
    a=v.get('inverse')[tag]
    b=v.get('exterior')[tag]
    raw=lzma.decompress((v.HERE/'inverse/sharp.xz').read_bytes())
    if key=='coefficients':a['kernels'][0][0][0][1]+=1
    if key=='map':b['weights'][0]=2
    if key=='division':b['division'][0][1]=-1
    if key=='output':a['rows']-=1
    if key=='inputs':b['cut'][1]-=1
    if key=='outer':b['bound']='1'
    if key=='lower':a['defect']='0'
    if key=='error':raw=raw[48:]
    with pytest.raises(ValueError):
        v.finite(a,b,tag,raw)

def test_failure_of_contraction():
    current=v.assemble()
    bad=v.get('residual')
    bad['norms']['residual']=str(Q(1,2**278))
    with pytest.raises(ValueError):
        v.contraction(bad,current['inverse'])

def test_constraint_gap():
    current=v.assemble()
    current['inverse']['sharp']['candidate']='2000000'
    with pytest.raises(ValueError):
        v.contraction(v.get('residual'),current['inverse'])
