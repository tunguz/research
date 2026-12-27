"""Exact first-contact bound for both signs and all eight metric strips."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm
import sympy as s

# Metric interval, lower |n| and upper |W|, all in units .001.
STRIPS=((0,470,0,202),(470,490,124,178),(490,500,150,169),
        (500,510,165,162),(510,520,180,155),(520,525,197,144),
        (525,530,208,137),(530,536,221,128))
M=350
n,k,w,p,z=s.symbols('n k W p z')
variables=(n,k,w,p,z)


def check(ok,why):
    if not ok:
        raise ArithmeticError(why)


def corner(i,j):
    """Return the polynomial after dividing by the exact vanishing factors."""
    def F(K,a,q):
        return (2*K-1)*a+2*(1+K)*q**3-3*K*q
    def den(l):
        return 1+k+(s.Rational(l,4)-k)*z**(4+l)
    f=z**10
    level=s.Rational(M,1000)
    b=2*(z**4-f)/3
    value=f*w+(1-f)*level
    q=z**4*n+b*w+(1-z**4-b)*p
    X=z**(4-j)*den(j)/(1+s.Rational(j,4))
    D=den(i)
    L=(1+s.Rational(i,4))*(1+k)
    # D F(L/D-1,value,q), collected before expansion.
    first=(2*L-3*D)*value+2*L*q**3-3*(L-D)*q
    num=X*first-D*f*(F(k,w,n)+s.Rational(5,2)*(1-X)*(level-w))
    raw=s.Poly(num,*variables,domain=s.QQ)
    factor=s.Poly((1-z)*z**(4-j),*variables,domain=s.QQ)
    divided=raw.exquo(factor)
    check(divided*factor==raw,'nonzero edge remainder')
    return divided


@lru_cache(None)
def columns(d,a,b):
    """Power basis to normalized Bernstein ordinates on [a,b]/1000."""
    # For monomial x^i the ordinate j is the expected product of i
    # draws without replacement among d-j copies of a and j of b.
    L=lcm(*(comb(d,i) for i in range(d+1)))
    mat=[]
    for i in range(d+1):
        row=[]
        for j in range(d+1):
            v=sum(comb(j,r)*comb(d-j,i-r)*b**r*a**(i-r) for r in range(i+1))
            row.append(v*1000**(d-i)*(L//comb(d,i)))
        mat.append(row)
    return 1000**d*L,mat


def change_axis(sparse,degree,interval):
    """Move first power axis to the back in Bernstein coordinates."""
    unit,mat=columns(degree,*interval)
    temp={}
    for key,c in sparse.items():
        tail=key[1:]
        row=mat[key[0]]
        if tail in temp:
            dest=temp[tail]
            for j,t in enumerate(row):
                dest[j]+=t*c
        else:
            temp[tail]=[t*c for t in row]
    return unit,{key+(j,):v for key,row in temp.items() for j,v in enumerate(row) if v}


def boxes(poly):
    deg=tuple(map(int,poly.degree_list()))
    common,integer=poly.clear_denoms(convert=True)
    sparse={key:int(a) for key,a in integer.terms()}
    expected=1
    for v in deg:
        expected*=v+1
    # The transforms on n,k,W are shared across the z,p subdivisions.
    for a,b,l,h in STRIPS:
        for sg in (-1,1):
            n_range=(l,340) if sg>0 else (-340,-l)
            weight=int(common)
            v=sparse
            for axis,ab in enumerate((n_range,(a,b),(-h,h))):
                scale,v=change_axis(v,deg[axis],ab)
                weight*=scale
            for left in range(-M,M,175):
                pscale,x=change_axis(v,deg[3],(left,left+175))
                for lo in (0,500):
                    zscale,y=change_axis(x,deg[4],(lo,lo+500))
                    check(len(y)==expected,'zero Bernstein value')
                    yield (a,sg,left,lo),Q(max(y.values()),weight*pscale*zscale),expected


def run():
    checked=0
    cases=[]
    for i,j in product(range(2),repeat=2):
        poly=corner(i,j)
        cells=list(boxes(poly))
        check(len(cells)==128,'missing contact box')
        key,top,count=max(cells,key=lambda v:v[1])
        check(top<-Q(1,1000),'contact sign')
        checked+=len(cells)*count
        cases.append(dict(i=i,j=j,degrees=list(map(int,poly.degree_list())),boxes=len(cells),
                          ordinates_per_box=count,maximum=str(top),worst_box=list(key)))
    return dict(strips=[list(row) for row in STRIPS],corners=cases,checked=checked,
                divided_upper='-0.001',edge_upper='-0.00008')


if __name__=='__main__':
    import json
    print(json.dumps(run(),indent=2))
