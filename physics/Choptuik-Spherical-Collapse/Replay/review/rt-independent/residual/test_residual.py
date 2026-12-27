"""Independent monomial polynomial controls and negative checks."""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from math import comb
from random import Random
import importlib.util
import json
import subprocess
import pytest

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('rt_poly_run',HERE/'proof.py')
r=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


class Polynomial(dict):
    """Integer coefficients in (exp(i time/2),xi,i), the last mod i^2+1."""
    def __init__(self,pairs):
        super().__init__()
        for key,value in pairs:
            self[key]=self.get(key,0)+value

    def __add__(self,v):return Polynomial(list(self.items())+list(v.items()))
    def __sub__(self,v):return self+(-1)*v

    def __mul__(self,v):
        if isinstance(v,int):return Polynomial((k,v*x) for k,x in self.items())
        return Polynomial(((a+d,b+e,c^f),(-1 if c*f else 1)*x*y)
                          for (a,b,c),x in self.items() for (d,e,f),y in v.items())
    __rmul__=__mul__

    def odd(self):return Polynomial((k,x) for k,x in self.items() if k[1]%2)

    def quotient(self):
        assert not any(x for (_,j,_),x in self.items()if j==0)
        return Polynomial(((m,j-1,c),x)for (m,j,c),x in self.items()if j)

    def twice_dt(self):
        return Polynomial(((m,j,1-c),(-1 if c else 1)*m*x)for (m,j,c),x in self.items())

    def differentiate(self):
        return Polynomial(((m,j-1,c),j*x)for (m,j,c),x in self.items()if j)

    def laurent(self):
        result=defaultdict(Q)
        for (m,j,c),x in self.items():
            if m>=0:
                for k in range(j//2+1):
                    result[m,j-2*k,c]+=Q(comb(j,k)*x,2**j)
        assert all(x.denominator==1 for x in result.values())
        return result


def reference(planes,mu,bits):
    one=Polynomial([((0,0,0),1)])
    xi=Polynomial([((0,1,0),1)])
    cheb=[one,xi]
    for i in range(2,len(planes[0][0])):cheb.append(2*xi*cheb[-1]-cheb[-2])
    def field(plane):
        terms=[]
        for m,row in enumerate(plane):
            for j,pair in enumerate(row):
                for c,x in enumerate(pair):
                    for t in ({m,-m} if x else []):
                        for (_,p,_),z in cheb[j].items():
                            a=(-x if c and t<0 else x)*(2 if j else 1)
                            terms.append(((t,p,c),a*z))
        return Polynomial(terms)
    fields=[field(f)for f in planes]
    A,B,D,F=fields
    c,e,g=[s.odd() for s in [B,D,F]]
    b,d,f=B-c,D-e,F-g
    # Parenthesize the monomial products differently than the transform.
    X=A*(A-4*c)
    quadratic=[4*(A*(b-d)+2*(f*g-b*e)),X+4*(2*b*b-c*c),
               4*((f+g)*(f-g)-b*b)-X,8*(b*f-c*g)]
    division=[Polynomial([]),(A+2*c).quotient(),(-1)*A.quotient(),2*g.quotient()]
    for j,(v,d,q) in enumerate(zip(fields,division,quadratic,strict=True)):
        radial=(one+xi)*v.differentiate()+v+d
        linear=4*mu*(radial if j else radial.odd())+2**(bits+1)*v.twice_dt()
        yield q.laurent(),(q+linear).laurent()


def make(M,N,bits,seed):
    gen=Random(seed)
    def number(i,m,n,c):
        if ((m%2)!=(i==3) or (not i and n%2==0) or (m==0 and c)
            or (i,m,n,c)==(3,1,0,0)):return 0
        return gen.randrange(-(1<<bits),1<<bits)
    return [[[[number(i,m,n,c)for c in (0,1)]for n in range(N)]for m in range(M)]for i in range(4)]


def text(planes,bits,mu,mubits):
    M,N=len(planes[0]),len(planes[0][0])
    header=f'mu_MultiField\nDyadicQ\nTwoExp -{mubits}\ncoeff {mu}\nMultiField\nnum_comp 4\n'
    body=f'Field\nTwoExp -{bits}\noff_m 0\noff_n 0\nnum_m {M}\nnum_n {N}\n'
    return header+''.join(body+json.dumps(a,separators=(',',':')).translate(str.maketrans('[]','()'))+'\n'
                          for a in planes)


@pytest.fixture(scope='module')
def native(tmp_path_factory):
    folder=tmp_path_factory.mktemp('residual')
    r.build(folder)
    return folder


@pytest.mark.parametrize('dims',[(6,8,24,1),(8,10,650,3),(2,2,70,5)])
def test_monomials_and_weighted_sums(native,dims):
    M,N,bits,seed=dims
    mu=(1<<(bits-3))+7
    fields=make(*dims)
    low=make(2,2,12,93)
    (native/'RefAplusB.dat').write_text(text(fields,bits,mu,bits))
    (native/'RefA.dat').write_text(text(low,12,3,32))
    (native/'fields').write_text(''.join(f'{p} {z}\n'for p,z in r.proth()))
    got=r.calc(native,3,(M,N,bits,2,2,12),True)
    for f,(q,res) in enumerate(reference(fields,mu,bits)):
        expected=sum(abs(x)*(2 if m else 1)*(2 if n else 1)*65**m*5**n*
                     2**(6*(2*M-1-m)+2*(2*N-1-n))for (m,n,k),x in res.items())
        assert got[f'row{f}']==expected
        for h in range(M):
            m=2*h+(f==3)
            exact=[z[m,n,k] for n in reversed(range(2*N)) for k in (0,1) for z in (q,res)]
            assert got[f'coeff{f*M+h}']==exact
    def norm(c):
        return sum(abs(c(f,m,n,k))*65**m*5**n*2**(6*(M-1-m)+2*(N-1-n)+(m!=0)+(n!=0))
                   for f in range(4) for m in range(M) for n in range(N) for k in (0,1))
    def short(f,m,n,k):
        return low[f][m][n][k] if m<2 and n<2 else 0
    assert got['base']==norm(short)
    assert got['diff']==norm(lambda f,m,n,k:fields[f][m][n][k]-2**(bits-12)*short(f,m,n,k))


@pytest.mark.parametrize('bad',['mu','parity','gauge','reality','capacity','modulus','repeated'])
def test_malformed(native,bad):
    f=make(4,6,32,55)
    if bad=='parity':f[0][0][0][0]=1
    if bad=='gauge':f[3][1][0][0]=1
    if bad=='reality':f[1][0][2][1]=1
    if bad=='capacity':f[0][0][1][0]=1<<699
    (native/'RefAplusB.dat').write_text(text(f,32,0 if bad=='mu' else 3,32))
    (native/'RefA.dat').write_text(text(make(2,2,12,88),12,3,32))
    p=r.proth()
    if bad=='modulus':p[0]=(p[0][0],1)
    if bad=='repeated':p[0]=p[1]
    (native/'fields').write_text(''.join(f'{a} {b}\n' for a,b in p))
    with pytest.raises(subprocess.CalledProcessError):
        r.calc(native,1,(4,6,32,2,2,12))


def test_signed_polarization():
    gen=Random(8)
    for _ in range(20):
        z=[gen.randrange(-18,19)for i in range(7)]
        a,b,c,d,e,f,g=z
        x,y,u,v,w,s,t=[gen.randrange(-18,19)for i in range(7)]
        primary=list(r.column(z))[:7]
        got=[sum(h*l for h,l in zip(vals,(x,y,u,v,w,s,t))) for vals in zip(*primary)]
        assert got==[4*((b-d)*x+(y-v)*a-2*y*e-2*b*w+2*f*t+2*g*s),
                     2*a*x-4*a*u-4*x*c+16*b*y-8*c*u,
                     8*(f*s-g*t-b*y)-2*a*x+4*a*u+4*x*c,
                     8*(b*s+y*f-c*t-u*g)]
    assert max(r.caps())==3


def test_raw_coarse_and_pins():
    blob=(r.INPUT/'RefA.dat').read_bytes()
    p=json.loads((r.HERE/'certificate.json').read_bytes())
    assert r.sha256(blob).hexdigest()==p['hashes']['RefA.dat']
    actual=r.kernels(r.parse_coarse(blob))
    assert [r.up(x)for x in actual[:10]]==p['primary_sectors']+p['sharp_sectors']
    assert r.up(actual[-1])==p['norms']['coarse']
    assert all(r.sha256((r.HERE/name).read_bytes()).hexdigest()==h for name,h in p['files'].items())
