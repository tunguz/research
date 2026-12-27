"""Direct rational controls for the phase, time and radial box layer."""
import ctypes as c
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import gzip
import json
import math
import subprocess

from flint import fmpz_mat
import pytest

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]


@pytest.fixture(scope='module')
def ranges(tmp_path_factory):
    out=tmp_path_factory.mktemp('range')/'range.so'
    subprocess.run(['clang++','-O3','-std=c++20','-ffp-contract=off','-frounding-math',
                    '-shared',str(HERE/'range.cpp'),'-o',str(out)],check=True)
    f=c.CDLL(str(out)).ranges
    f.argtypes=[c.POINTER(c.c_char_p),c.c_int,c.c_int,c.c_int,c.c_int,c.POINTER(c.c_double)]
    f.restype=c.c_int
    return f


def run(f,raw,n,k,j,d,fail=False):
    src=(c.c_char_p*9)(*raw)
    out=(c.c_double*(max(1,14*n*k)))()
    code=f(src,n,k,j,d,out)
    assert (code!=0)==fail
    return out


@lru_cache(None)
def exact_inverse(j,d):
    # Rational Vandermonde inversion by FLINT-independent elimination.
    x=[Q(i*d,4)-2*j-1 for i in range(9)]
    rows=[[t**a for a in range(9)]+[Q(int(i==a)) for a in range(9)] for i,t in enumerate(x)]
    for i in range(9):
        div=rows[i][i]
        rows[i]=[v/div for v in rows[i]]
        for a,row in enumerate(rows):
            if a!=i:
                rows[a]=[r-row[i]*q for r,q in zip(row,rows[i],strict=True)]
    den=math.lcm(*(v.denominator for row in rows for v in row[9:]))
    return fmpz_mat([[int(v*den) for v in row[9:]] for row in rows]),den


@lru_cache(None)
def basis(n,k,i,h):
    # T_j(x)*n^j via an integer recurrence, time powers by exact integers.
    z=2*i-n
    T=[1,z]
    for j in range(2,193):
        T.append(2*z*T[-1]-n*n*T[-2])
    R=[v*n**(192-j) for j,v in enumerate(T)]
    P=[(2*h-k)**a*k**(16-a) for a in range(17)]
    return fmpz_mat(17*193,1,[p*r for p in P for r in R])


def verify_boxes(out,raw,n,k,j,d,points):
    data=list(map(json.loads,raw))
    matrix,den=exact_inverse(j,d)
    w=[3*n*n*t*(t-1)+k*k*a*a*(a*a-1) for t in range(17) for a in range(193)]
    a0=den*2**104
    ratios=[]
    for f in range(7):
        tensor=[]
        for chart in data:
            cols=[0]*(193*17)
            for t,row in enumerate(chart[f]):
                cols[193*t:193*t+len(row)]=row
            tensor.append(cols)
        mat=fmpz_mat(tensor)
        coeff=matrix*mat
        C=Q(sum(abs(int(item))*cost for item,cost in zip(coeff.entries(),w*9,strict=True)),
            a0*6*n*n*k*k)
        M=Q(sum(abs(int(matrix[i,h]))*sum(map(abs,tensor[h])) for i in range(9)
                for h in range(9)),a0)
        for i,h in points:
            values=[]
            for a in (i,i+1):
                for b in (h,h+1):
                    p=list(map(int,(coeff*basis(n,k,a,b)).entries()))
                    e=sum(abs(v) for v in p[1:])
                    values.extend([Q(p[0]+sign*e,a0*n**192*k**16) for sign in (-1,1)])
            idx=14*(n*h+i)+2*f
            l,r=map(Q,out[idx:idx+2])
            lo,hi=min(values)-C,max(values)+C
            assert l<=lo<=hi<=r
            gap=max(lo-l,r-hi)
            assert gap<=C*Q(1,1<<32)+M*Q(1,1<<31)+Q(1,1<<910)
            if hi>lo:
                ratios.append(gap/(hi-lo))
    return max(ratios,default=Q(0))


@pytest.mark.parametrize('n,k,j,d',[(512,4,1,4),(1024,8,7,8)])
def test_raw_clock(ranges,n,k,j,d):
    raw=[gzip.open(ROOT/f'tmp/stage4-clock/0/{i}/0000.gz').read() for i in range(9)]
    out=run(ranges,raw,n,k,j,d)
    peak=verify_boxes(out,raw,n,k,j,d,[(0,0),(n//3,k//2),(n-1,k-1)])
    print('Worst extra width per end / exact width',float(peak))


def test_high_degree_and_cache(ranges):
    def chart(i):
        row=[[i+3]]+[[0]]*15+[[0]*192+[(-1)**i*(2**104-i)]]
        return json.dumps([row]*7).encode()
    raw=[chart(i) for i in range(9)]
    for part,parts in [(0,1),(4095,4096)]:
        out=run(ranges,raw,512,1,part,parts)
        verify_boxes(out,raw,512,1,part,parts,[(0,0),(511,0)])
    # A new byte sequence with the same grid must not reuse the old vertices.
    empty=[json.dumps([[[0]]]*7).encode()]*9
    out=run(ranges,empty,512,1,0,1)
    assert max(map(abs,out))<2**-900


def test_rejection(ranges):
    raw=[json.dumps([[[1]]]*7).encode()]*9
    for args in [(2,4,0,1),(512,7,0,1),(512,4,2,2),(512,4,0,4097)]:
        run(ranges,raw,*args,fail=True)
    raw[0]=b'[[['+b'1'*47+b']]]'
    run(ranges,raw,512,4,0,1,fail=True)
