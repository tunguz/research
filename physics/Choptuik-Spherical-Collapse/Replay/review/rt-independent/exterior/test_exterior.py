"""Independent controls on the RT high columns, including full folded real inputs."""
from fractions import Fraction as Q
import json
from pathlib import Path
from itertools import product
import importlib.util

import pytest
from flint import arb as R, acb as Z, ctx

here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('rt_high_columns',here/'proof.py')
o=importlib.util.module_from_spec(spec)
spec.loader.exec_module(o)


def basis(a,b,c,d,e,f,g,sharp):
    # Four derivatives of the selected quadratic, columns packed by sector.
    if sharp:
        return [(2*(b-d),a-2*c),(-a-2*e,4*b-2*c-a),(2*(b+d),4*b-2*c-a)]
    return [(2*(b-d),a-2*c,2*c-a,0),
            (2*a-4*e,8*b,-4*b,4*f),
            (0,-2*a-4*c,2*a,-4*g),
            (-2*a,0,0,0),
            (-4*b,0,0,0),
            (4*g,0,4*f,4*b),
            (4*f,0,-4*g,-4*c)]


def test_kernels():
    for sharp,j in product([False,True],range(7)):
        unit=[int(i==j) for i in range(7)]
        ref=basis(*unit,sharp)
        assert [tuple(row[j] for row in col) for col in o.matrix(sharp)]==ref


@pytest.fixture(scope='module')
def checkers(tmp_path_factory):
    so=o.compile_solver(tmp_path_factory.mktemp('rtbox'))
    fn=o.load(so)
    return fn,o.coarse()


def physical(fields,sharp,index,m,n,imag):
    """Exact signed forcing, followed by unscaled triangular inversion in balls."""
    with ctx.workprec(896):
        weights=o.SETS['sharp' if sharp else 'primary'][1]
        nr=len(weights)
        nx=m+41
        ny=n+101
        src=[[[[0,0] for _ in range(ny)] for _ in range(nx)] for _ in range(nr)]
        # Place all four signed copies of an input before taking any norms.
        for signed_m in {m,-m}:
            for signed_n in {n,-n}:
                for u,j in product(range(-40,41),range(-100,101)):
                    F=signed_m+u
                    k=signed_n+j
                    if F<0 or k<0:continue
                    for s in range(2):
                        a=[]
                        for idx,field in enumerate(fields):
                            value=field[abs(u)][abs(j)][s]*(-1 if s and u<0 else 1)
                            if idx==0:a.append(value)
                            else:a.extend([value if j%2==p else 0 for p in range(2)])
                        rows=basis(*a,sharp)[index]
                        sign=(-1 if imag and signed_m<0 else 1)*(-1 if s and imag else 1)
                        for out,v in enumerate(rows):
                            src[out][F][k][s^imag]+=sign*v
        # Divide the Chebyshev input by x by solving the tridiagonal product.
        # For odd n the convention at zero divides T_1's doubled amplitude by x.
        if n%2:
            div=([0,1] if index==0 else [0,0]) if sharp else {
                     0:[0,1,-1,0],2:[0,2,0,0],6:[0,0,0,2]}.get(index,[0]*4)
            for j,g in enumerate(div):
                prev=0
                for k in range(n-1,-1,-2):
                    prev=(2 if k==n-1 else 0)-prev
                    src[j][m][k][imag]+=prev*g*(722873400<<39)
        t=R(65)/64
        r=R(5)/4
        mu=R(722873400)/2**32
        radial=[r**(k-n)*(1+(k>0))/(1+(n>0)) for k in range(ny)]
        total=R(0)
        for j,data in enumerate(src):
            for F,seq in enumerate(data):
                if not any(x or y for x,y in seq):continue
                limit=Z(0)
                line=R(0)
                # Solve D u + 2 mu sum_{j>k} j u_j = f, keeping odd degrees in row 1.
                for k in range(ny-1,-1,-1):
                    x,y=seq[k]
                    if j==0 and k%2==0:
                        assert x==y==0
                        continue
                    if F==0:assert y==0
                    u=(Z(x,y)/2**71-2*mu*limit)/Z((k+1)*mu,R(F)/2)
                    limit+=k*u
                    line+=radial[k]*(abs(u.real)+abs(u.imag))
                total+=t**(F-m)*line*(1+(F>0))/(1+(m>0))*weights[j]/weights[o.COLUMNS[index]]
        return total


@pytest.mark.parametrize('tag,index,m,n',[
 ('primary',0,28,175), ('primary',1,50,174), ('primary',2,58,121),
 ('primary',3,62,0), ('primary',4,0,175), ('primary',5,1,176),
 ('primary',6,7,175), ('sharp',0,0,79), ('sharp',1,20,78),
 ('sharp',2,2,79), ('sharp',2,26,1), ('primary',1,58,122), ('sharp',0,0,123)])
def test_signed_real_columns(checkers,tag,index,m,n):
    fn,fields=checkers
    cut,H=o.SETS[tag]
    sharp=tag=='sharp'
    table,meta,_,_,tail=o.profiles(o.source(fields),sharp,index,H)
    native=o.bind(fn,table,meta,H[o.COLUMNS[index]])
    leaves=json.loads((here/'leaves.json').read_bytes())[tag][index]
    square,=[z for z in leaves if z[0]<=m<=z[1] and z[2]<=n<=z[3]]
    assert square[-1]==native(*square[:4])
    point=native(m,m,n,n)
    for imag in [0,1] if m else [0]:
        cost=physical(fields,sharp,index,m,n,imag)
        assert 0<cost<1
        for price in [square[-1],point]:
            q=Q(price,o.PREC)+tail
            assert cost<R(q.numerator)/q.denominator


def test_coverage():
    leaves=json.loads((here/'leaves.json').read_bytes())
    for name,(cut,H) in o.SETS.items():
        for i,rows in enumerate(leaves[name]):
            assert o.certify(cut,i,rows)>0
            for broken in [rows[:-1],rows+rows[:1]]:
                with pytest.raises(ValueError):
                    o.certify(cut,i,broken)


def test_native_refuses_mixed_axis(checkers):
    fn,raw=checkers
    args=o.profiles(o.source(raw),True,1,[1,1])
    box=o.bind(fn,args[0],args[1],1)
    with pytest.raises(ValueError):
        box(26,26,0,2)


def test_zero_degree_residual_after_last_shift(checkers):
    # Force degree one exactly at the last downward shift, n=122.
    # D_1=2 mu, E_0=0, so u_0=-sigma/mu while u_1=1/(2 mu).
    # A proposal truncated at the last nonzero forcing must charge u_0.
    fn,_=checkers
    arr=[0]*((101+o.T)*2)
    arr[0]=o.SCALE
    row=o.bind(fn,arr,[1,0,1],1)
    bound=Q(row(0,0,122,122),o.PREC)
    assert bound>=(1+1/o.R)/(2*o.MU)
