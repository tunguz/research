"""Arithmetic comparisons on elementary solutions and manufactured interval data."""
from fractions import Fraction as Q
from types import SimpleNamespace as NS
from math import factorial
import pytest
from flint import arb as R, ctx

import return_bounds as rb
import propagate as p


@pytest.fixture(autouse=True)
def precision():
    with ctx.workprec(180):
        yield


def cells(m=8):
    for i in range(m):
        a,b=R(i)/m,R(i+1)/m
        y=a.union(b)
        yield NS(a=a,b=b,dt=b-a,square=(b*b-a*a)/2,y=y,J=R(1),E=R(1),
                 logratio=(b/a).log() if i else None,w=R(0),n=R(0))


def test_physical_mean_nonconstant():
    mesh=list(cells())
    for k in range(4):
        for v,box in zip(mesh,rb.physical_mean(mesh,k,lambda x:x.y**2),strict=True):
            for y in [v.a,(v.a+v.b)/2,v.b]:
                assert box.contains(y*y/(k+3))
    # Signed partial cells can decrease a prefix average.
    f=list(rb.physical_mean(mesh,0,lambda v:1-3*v.y))
    assert f[-1].contains(-R(1)/2) and f[0].contains(R(1))


def test_zero_field_preserves_coordinates():
    grid=list(cells())
    ends=[v.b for v in grid]
    rb.segment(grid,R(1),R(0))
    for v,b in zip(grid,ends,strict=True):
        assert v.b==b and v.beta.contains(1) and v.S.contains(0)
    rb.moments(grid)
    for i,v in enumerate(grid):
        r,e=rb.energy_row(v,i)
        assert r==0 and e==0
    grid[2].b=grid[2].beta
    with pytest.raises(ArithmeticError,match='radial mesh'):
        list(rb.physical_mean(grid,2,lambda v:v.G))
    grid=list(cells())
    grid[3].a=R(0)
    with pytest.raises(ArithmeticError,match='radial mesh'):
        rb.segment(grid,R(1),R(0))


def test_manufactured_wave_and_cone():
    # n=(1+y^2)^(-1/2), G=3(1+y^2)/4, beta=(3+y^2)/4.
    # The exact worst mean of b_y is 1/2 at the outer endpoint.
    grid=list(cells(64))
    for v in grid:
        v.n=1/(1+v.y**2).sqrt()
        v.w=2*v.n-v.y**2*v.n**3
    rb.segment(grid,R(3)/4,R(0))
    for v in grid:
        assert v.S.contains(R(1)/2)
        for y in (v.a,(v.a+v.b)/2,v.b):
            assert v.beta.contains((3+y*y)/4)
            assert v.G.contains(3*(1+y*y)/4)
    assert R(1)/2<=rb.suffix_bound(grid)<R('.57')
    grid[4].dy=R(0)
    with pytest.raises(ArithmeticError,match='mass'):
        rb.suffix_bound(grid)


def test_two_cell_suffix():
    # A high derivative on the first cell affects a proper suffix only
    # in proportion to its length. Extreme cell lengths give the maximum.
    grid=[NS(dy=R('.25 +/-.01'),by=R(2),y=R(1),beta=R(0)),
          NS(dy=R('.75 +/-.01'),by=R(0),y=R(1),beta=R(0))]
    assert R('.52')<=rb.suffix_bound(grid)<R('.52001')


def test_centered_covariance_value():
    # n=z, beta=G=1, w_*=n, S=0, y=1/2. Integrate independently
    # on the two triangles using exact polynomial coefficients.
    y=R(1)/2
    v=NS(A=4*y*y,d=-4*y,S=R(0),by=R(0),M=y*(1-y),Q=(1-y)**2/2,
         dm=-2*y,var=4*y*y/3,mix=-y**3/2,ll=y**3/5,rr=R(1)/60,
         dy=R(1),y=y)
    row,h=rb.energy_row(v,1)
    # a X - d Q = 3 z^2, d(z) (M(y)-Q(y)) = -z/2.
    integral=9*y**5/5-3*y**4/4+y**3/12
    norm2=4*y**5/5+4*v.rr
    assert h>=integral.lower()/2 and abs(h-integral/2)<R('1e-40')
    assert row*row>=norm2.lower() and abs(row*row-norm2)<R('1e-40')


def test_first_cell_no_log():
    v=NS(A=R(1),ll=R(4),d=R(2),rr=R(3),y=R(1)/4,S=R(4),dy=R(1)/4)
    assert rb.energy_row(v,0)==(R(6),R(9))


def test_signed_rounding():
    for x in (Q(1,7),-Q(5,3),Q(0),Q(617,10**40)):
        assert Q(p.decimal(x,23,True))<=x<=Q(p.decimal(x,23))
    assert rb.outward(R(1)/3)==10**18//3+1
    with pytest.raises(ArithmeticError):
        rb.outward(R(-1))


def test_integer_step():
    U=p.UNIT
    a=[[0]*5 for _ in range(5)]
    for j in range(4):
        a[j+1][j]=U
    start=[U,0,0,0,0]
    finished=p.step(a,start)
    for j,v in enumerate(finished):
        assert Q(1,factorial(j))<=Q(v,U)<=Q(1,factorial(j))+Q(5,U)
    for j in range(5):
        a[j][j]=U//8
    for j,v in enumerate(p.step(a,start)):
        exact=(R(1)/8).exp()/factorial(j)
        # The whole term of degree P pays for the uncomputed tail.
        allowance=R(1)/(factorial(j)*8**(p.P-j)*factorial(p.P-j))
        assert exact<R(v)/U<exact+allowance+R('1e-38')
    a[0][0]=20*U
    with pytest.raises(ValueError,match='Taylor'):
        p.step(a,start)
    a[1][0]=-1
    with pytest.raises(ValueError,match='positive'):
        p.step(a,start)


def test_machin():
    lo,hi=p.pi()
    with ctx.workprec(360):
        assert R(lo.numerator)/lo.denominator<R.pi()<R(hi.numerator)/hi.denominator
