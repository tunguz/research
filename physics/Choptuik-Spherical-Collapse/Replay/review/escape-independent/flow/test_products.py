"""Control computation in unscaled Chebyshev coefficients over the rationals."""
from fractions import Fraction as Q
from collections import defaultdict
import json,os,ctypes as c,random
import pytest
import nodes,prices,shape,everywhere
from shape_nodes import compile_shape

class Series(dict):
    def __init__(self,entries):
        super().__init__()
        for k,x in entries:
            self[k]=self.get(k,Q(0))+x
    def __add__(self,b):return Series(list(self.items())+list(b.items()))
    def __sub__(self,b):return self+(-1)*b
    def __mul__(self,b):
        if not isinstance(b,Series):return Series((k,b*x)for k,x in self.items())
        return Series(((i+j,v),x*y/2)for (i,h),x in self.items()
                      for (j,k),y in b.items() for v in [h+k,abs(h-k)])
    __rmul__=__mul__
    def axis(self):return Series(((i,0),(-1)**h*x)for (i,h),x in self.items())
    def radial(self):
        return Series(((i,j),2*h*(1 if j==0 else 2)*x)
                      for (i,h),x in self.items()for j in range(h-1,-1,-2))
    def time(self):return Series(((i-1,h),i*x)for (i,h),x in self.items()if i)
    def norm(self):return sum(map(abs,self.values()),Q(0))

def reference(data,scale,step,beta):
    l,m,w,k,n,g,d=[Series(((i,h),Q(x,scale))for i,row in enumerate(f)
                     for h,x in enumerate(row)) for f in data]
    one=Series([((0,0),Q(1))])
    y=Series([((0,i),Q(1,2)) for i in [0,1]])
    def adv(f):return 2*step*f.time()+beta*(y-one)*f.radial()
    # Differentiate the entire quadratic product before subtracting the current.
    h=2*y*g*n*n*k*l
    def flux(B,rhs):
        return ((k*k*B).radial()*y+2*k*k*B-k*rhs).norm()/2
    return [((k*y).radial()-l).norm(),(m-l*w).norm(),
            flux(n,w),(g.axis()-one).norm()+(g.radial()-h).norm(),
            flux(d,h),(adv(l)+beta*l.axis()*l*d).norm(),
            (adv(m)+beta*(m-l.axis()*l*l*n*(2*y*k*g*n*n-3*d))).norm()]

@pytest.fixture(scope='module')
def libs(tmp_path_factory):
    folder=tmp_path_factory.mktemp('native')
    home=os.getenv('GMP_PREFIX')
    return (nodes.compile_lib(folder,home),compile_shape(folder,home),everywhere.native(folder,home))

@pytest.mark.parametrize('bits,precision,high',[(104,140,False),(164,194,True)])
def test_signed_tensors(libs,bits,precision,high):
    nodes.init(libs[int(high)])
    rng=random.Random(104575)
    for mode in range(5):
        scale=2**bits
        def pick():
            if mode==0:return 0
            if mode==1:return rng.randrange(-4,5)*(scale//4)
            if mode==2:return rng.randrange(-100,101)
            return rng.randrange(-scale,scale)
        fields=[[[pick()for _ in range(rng.randrange(1,5))]
                 for k in range(rng.randrange(1,4))]for m in range(7)]
        step=250 if high else 500
        beta=Q(1) if high else Q(13,11)
        expected=reference(fields,scale,step,beta)
        out=c.create_string_buffer(4096)
        assert not nodes.fn(json.dumps(fields).encode(),step,beta.numerator,beta.denominator,out,len(out))
        actual=[Q(int(x),beta.denominator<<(precision+1))for x in out.value.split()]
        for a,b in zip(actual,expected,strict=True):
            assert 0<=a-b<Q(1<<45,1<<precision)
            if mode<=1:assert a==b

def test_phase_linear_and_alias(libs):
    everywhere.initialize(libs[2])
    raw=(c.c_char_p*9)(*[json.dumps([[[2*j-5,j**8,2-j**5,-3*j**8]]]*7).encode()for j in range(9)])
    out=c.create_string_buffer(400000)
    assert not everywhere.fn(raw,everywhere.matrix,out,len(out))
    costs=list(map(int,out.value.split()))
    p=Series([((0,1),Q(4**8)),((0,3),Q(-3*4**8))])
    delta=Series([((0,0),Q(-1,2)),((0,1),Q(1,2))])
    assert costs[72:74]==[everywhere.FAC*(delta*p.radial()+m*p).norm() for m in [0,1]]
    leb,slope,alias=prices.caps()
    assert all(x==0 for x in alias[:9]) and min(alias[9:])>0
    assert leb<11 and slope==255

def test_stencil_orders():
    for j in range(5):
        values=[i**j for i in range(-2,3)]
        assert [shape.at(values,i) for i in range(5)]==[24*(i==j)for i in range(5)]
        assert [sum(a*b for a,b in zip(values,r)) for r in shape.stencil]==[24*(i==j)for i in range(5)]
    assert max(len(a)for a in shape.tail([[Q(1)]*5]*8))==33
