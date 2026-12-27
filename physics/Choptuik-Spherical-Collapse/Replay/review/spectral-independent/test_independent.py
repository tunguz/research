from fractions import Fraction
from itertools import product
import pytest
import numpy as np
from flint import arb as R, acb as C, arb_mat as Mat, ctx
import temporal as t
import finite as f
import close
import strip


@pytest.fixture(autouse=True)
def precision():
    with ctx.workprec(192):
        yield


def test_binary_units():
    a=np.array([-250.,-1.5,-0.,2.**-1074,3.14,99,2.**-42,-2.**-51])
    assert list(t.fixed(a))==[int(Fraction(x)*t.S) for x in a]
    with pytest.raises(ValueError):
        t.fixed(a,exact=True)
    for x in (256.,np.nan,-np.inf):
        with pytest.raises(ValueError):
            t.fixed(np.array([x]))


def test_all_quintics_in_both_orientations():
    for half,k in product(range(2),range(6)):
        p=t.stencil(half)
        for j in range(7):
            u=Fraction(j,6)
            v=sum(w*(n-2)**k*u**i for i,row in enumerate(p)
                  for n,w in enumerate(row))/t.D
            assert v==((half+u)/2)**k


def test_integers_wrap_and_overflow():
    x=np.array([2,-1,7,11,20,-100,0,250],dtype=np.int64)[:,None,None]
    assert t.difference(x,2)[-1,0,0]==250-2*2-1
    assert t.peak(x*t.S)>=250
    with pytest.raises(ValueError):
        t.difference(x*2**52,6)
    with pytest.raises(ValueError):
        t.interpolate(x*2**52)


def test_averaged_derivatives():
    for k,j in product([1,14,194],[2,6]):
        a=k*R.pi()/1024
        delta=(2*a.sin())**j*a.cos()
        assert t.derivative(delta,j,k,R(0))>(2*a)**j
    with pytest.raises(ValueError):
        t.derivative(R(1),6,512,R(0))


def test_strip_angular_conversion():
    # A single complex conjugate pair with a nonconstant radial harmonic.
    raw={(4,1,3):(strip.phase.DEN,2*strip.phase.DEN)}
    width=R(3)/5
    cells=list(strip.radial(raw,4,[R(1),(width/2).cosh()],R(0),13,2,4))
    for j,(low,mag) in enumerate(cells):
        for i in (j,j+1):
            T=(-(R(i)/26).sin_pi()).chebyshev_t(3)
            z=C(1,2)*C(-width/2,R(7)/11).exp()+C(1,-2)*C(width/2,-R(7)/11).exp()
            assert (2*T*z).real>low and abs(2*T*z)<mag


def test_schur_boundary_and_repeated_roots():
    p=[R(1)]
    for v in [-5,-5,0,0,R(1)/4,3]:
        p=[x-y*v for x,y in zip([R(0)]+p,p+[R(0)])]
    assert f.schur(p)[0]==3
    with pytest.raises(ArithmeticError):
        f.schur([R(1),R(0),R(1)])
    with pytest.raises(ValueError):
        f.schur([R(0)])


def test_polynomial_contour_exact_rank_and_peak():
    # F=diag(0,3), one observation/control. No direct propagation across blocks.
    I=Mat([[1,0],[0,1]])
    a=f.leaf((Mat([[0,0],[0,3]]),[I],[I],[[R(0)]]),R(1),True)
    z=f.contour(a,R(1),R(1))
    assert z['inside']==1
    assert (R(5)/4).sqrt()<R(z['gains'][0][0])<R('1.1181')
    with pytest.raises(ValueError):
        f.contour(a,R(1),R(3))


def test_noncommuting_block_pairs():
    seq=[]
    for j in range(1,5):
        a=Mat([[1,j],[1-j,1]])/3
        u=Mat([[1,j]])
        b=Mat([[j],[2-j]])
        seq.append((a,u,b))
    agg=f.combine(f.leaf((a,[u.transpose()*u],[b*b.transpose()],[[R(0)]]),
                          R(1),True) for a,u,b in seq)
    I=Mat([[1,0],[0,1]])
    def walk(l,h):
        x=I
        for k in range(l,h):
            x=seq[k][0]*x
        return x
    z=R(2)
    resolvent=(z*I+walk(0,4)).inv()
    s=R(0)
    for i,(_,u,_) in enumerate(seq):
        for j,(_,_,b) in enumerate(seq):
            mid=walk(0,i)*resolvent*walk(j+1,4)
            if i>j:
                mid-=walk(j+1,i)
            s+=(u*mid*b)[0,0]**2
    _,den,num=f.at_root(agg,R(1),z,C(1))
    assert (num/den).overlaps(s)
    agg.X=((agg.X[0][0]*(-1),),)
    assert not (f.at_root(agg,R(1),z,C(1))[2]/den).overlaps(s)


def test_second_derivative_fill():
    n=5
    v=[1+(R(2*n*j)/24).cos_pi() for j in range(24)]
    grid,fee=f.interpolate(v,n,65)
    for j in range(65):
        value=1+(R(n*(2*j+1))/65).cos_pi()
        assert abs(value-(grid[j]+grid[(j+1)%65])/2)<fee
    with pytest.raises(ValueError):
        f.interpolate(v,4,65)


def test_forward_and_contour_rejections():
    bad={'inside':78,'outside':3,'steps':'z'*78+'r'*3,'schur_gap_floor':'0.01',
         'det_square_floor':'0.3','gains':[['1','100']]*3}
    with pytest.raises(ValueError,match='circle'):
        close.inner(bad,R('.1683'),R('.896'),[R('.01')]*3,R('.1'),R(200))
    with pytest.raises(ValueError,match='powers'):
        close.dominant([['5','2'],['50','1'],['1','5']],R('5e-16'),R('1.7227'))
    with pytest.raises(ValueError,match='forward feedback'):
        close.forward({'causal':bad['gains']},R('.1683'),R(60),[R('.1')]*3,R('.1'))
