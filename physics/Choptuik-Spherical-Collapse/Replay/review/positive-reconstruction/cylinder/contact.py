"""Exact joint contact comparison on eight physical strips."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial, lcm

ZERO=(0,0,0,0,0)
# Endpoints of 1000*k, then (lower abs(n),upper abs(W)) in thousandths.
KNOTS=(0,470,490,500,510,520,525,530,536)
LIMITS=((0,202),(124,178),(150,169),(165,162),(180,155),(197,144),(208,137),(221,128))


def check(ok,msg):
    if not ok:
        raise ValueError(msg)


class Terms(dict):
    def __init__(self,obj):
        super().__init__(obj if isinstance(obj,dict) else {ZERO:F(obj)})

    def __add__(self,v):
        a=Terms(self)
        for m,c in Terms(v).items():
            a[m]=a.get(m,0)+c
        return a

    __radd__=__add__

    def __sub__(self,v):
        return self+(-1)*Terms(v)

    def __rsub__(self,v):
        return Terms(v)-self

    def __mul__(self,v):
        a=defaultdict(F)
        v=Terms(v)
        for m,c in self.items():
            for h,g in v.items():
                a[tuple(x+y for x,y in zip(m,h,strict=True))]+=c*g
        return Terms(a)

    __rmul__=__mul__

    def __pow__(self,i):
        a=Terms(1)
        for _ in range(i):
            a*=self
        return a

    def __truediv__(self,v):
        return self*F(1,v)

    def nonzero(self):
        return {m:c for m,c in self.items() if c}

    def evaluate(self,args):
        return sum(c*product_powers(m,args) for m,c in self.items())


def product_powers(m,args):
    a=1
    for x,i in zip(args,m,strict=True):
        a*=x**i
    return a


def cleared(i,j):
    z,k,n,w,p=(Terms({tuple(int(t==s) for t in range(5)):F(1)}) for s in range(5))
    C=F(7,20)
    f=z**10
    Q=C+f*(w-C)
    q=p+z**4*(n-p)+(z**4-f)*(w-p)*F(2,3)
    d=1+k+(F(i,4)-k)*z**(4+i)
    h=(1+F(i,4))*(1+k)
    L=(1+k+(F(j,4)-k)*z**(4+j))/(1+F(j,4))
    fedge=(2*k-1)*w+2*(1+k)*n**3-3*k*n
    # D_i H(K_i,X_j) / z^(4-j).
    val=L*((2*h-3*d)*Q+2*h*q**3-3*(h-d)*q)
    val-=z**(6+j)*d*(fedge+F(5,2)*(1-z**(4-j)*L)*(C-w))
    # Exact division by 1-z. Each other-monomial slice must telescope.
    out=defaultdict(F)
    for (power,*key),v in val.nonzero().items():
        for r in range(power):
            out[r,*key]-=v
    q=Terms(out)
    check((val-(1-z)*q).nonzero()=={},'edge division')
    row=q.nonzero()
    dims=tuple(max(axis) for axis in zip(*row))
    check(dims==(33+j,2,3,3,3),'contact degree')
    den=lcm(*(x.denominator for x in row.values()))
    return {k:int(v*den) for k,v in row.items()},den,dims


@cache
def basis(degree,left,right,den):
    """Integer matrix times univariate power rows, output in Bernstein form."""
    check(left<right and den>0,'box orientation')
    D=factorial(degree)*den**degree
    def entry(i,r):
        v=sum(comb(i,t)*comb(degree-i,r-t)*left**(i-t)*right**t
              for t in range(max(0,r-degree+i),min(i,r)+1))
        return v*den**(degree-i)*factorial(r)*factorial(degree-r)
    return [[entry(i,r) for r in range(degree+1)] for i in range(degree+1)],D


def transform(values,scale,degrees,axis,domain):
    m,d=basis(degrees[axis],*domain)
    result=defaultdict(int)
    for mon,v in values.items():
        pre,post=mon[:axis],mon[axis+1:]
        for k,c in enumerate(m[mon[axis]]):
            if c:
                result[pre+(k,)+post]+=v*c
    return result,d*scale


def solve(margin=F(1,1000)):
    by_strip=[F(-100)]*8
    count=boxes=0
    worst=None
    for i,j in product(range(2),repeat=2):
        val,den,dims=cleared(i,j)
        for half in range(2):
            z=transform(val,den,dims,0,(half,half+1,2))
            for row,(lower,cap) in enumerate(LIMITS):
                k=transform(*z,dims,1,(KNOTS[row],KNOTS[row+1],1000))
                w=transform(*k,dims,3,(-cap,cap,1000))
                for sign in (-1,1):
                    n=transform(*w,dims,2,(-340,-lower,1000) if sign<0 else (lower,340,1000))
                    for h in range(-2,2):
                        c,b=transform(*n,dims,4,(175*h,175*(h+1),1000))
                        check(len(c)==(34+j)*3*4**3,'incomplete box')
                        m=max(c.values())
                        bound=F(m,b)
                        check(bound < -margin,'contact sign')
                        if bound>max(by_strip):
                            worst=[i,j,half,row,sign,h,*max(c,key=c.get)]
                        by_strip[row]=max(by_strip[row],bound)
                        boxes+=1
                        count+=len(c)
    check(boxes==512 and count==3391488,'contact count')
    return dict(boxes=boxes,ordinates=count,margin=str(margin),knots=KNOTS,limits=LIMITS,
                upper_by_strip=list(map(str,by_strip)),worst_box_and_indices=worst)


if __name__=='__main__':
    print(solve())
