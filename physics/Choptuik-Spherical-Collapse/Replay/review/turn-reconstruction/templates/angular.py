"""Integer Fourier samples, angular chord costs, and moving weight minima."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod
from jets import S, mass, up, check
from raw import basis

B=1<<120
N=8192
PAD=F('1e-5')


@lru_cache(maxsize=None)
def roots(n):
    """Twiddle components nearest the center of half-angle intervals."""
    check(n>=2 and n&(n-1)==0,'grid')
    v=[(B,B),(-B,-B)]
    while len(v)<=n:
        prev=v
        v=[]
        for a,b in prev:
            l=isqrt((B+a)*B//2)
            h=min(B,isqrt((B+b)*B//2)+1)
            v.append((l,h))
        v[-1]=(0,0)
        v.extend([(-b,-a) for a,b in reversed(v[:-1])])
    a=[(x+y)//2 for x,y in v]
    e=max(y-x for x,y in v)
    # exp(i*pi*j/n) on [0,pi]
    return [(a[j],a[abs(n//2-j)]) for j in range(n)],e


def samples(row,n):
    """Real cosine sum of integer coefficients with absolute error e."""
    check(len(row)<=n+1,'degree')
    tw,delta=roots(n)
    p=[(x,0) for x in row]+[(0,0)]*(2*n-len(row))
    k=0
    for j in range(1,2*n):
        bit=n
        while k&bit:
            k^=bit
            bit>>=1
        k^=bit
        if j<k:
            p[j],p[k]=p[k],p[j]
    e=0
    step=1
    while step<2*n:
        bound=0
        for start in range(0,2*n,2*step):
            for j in range(step):
                i=start+j
                u,v=p[i]
                x,y=p[i+step]
                bound=max(bound,abs(x)+abs(y))
                c,s=tw[j*(n//step)]
                r=(c*x-s*y)//B
                h=(c*y+s*x)//B
                p[i],p[i+step]=(u+r,v+h),(u-r,v-h)
        e=2*e+2+up(2*bound*delta,B)
        step*=2
    return [x for x,y in p[:n+1]],e


def chords(row,n):
    v,e=samples(row,n)
    e+=up(10*sum(j*j*abs(x) for j,x in enumerate(row)),8*n*n)
    return v,e


def weight(knots,l,h):
    """Lower q at X=(1+Z)/2 for Z in [l,h] in units of 1/S."""
    a,b=max(0,(l+S)*64),min(128*S,(h+S)*64)
    check(0<=a<=b<=128*S,'radial image')

    def end(x):
        k=min(x//S,127)
        return knots[k]*S+(knots[k+1]-knots[k])*(x-k*S)
    return min(end(a),end(b),*(v*S for v in knots[a//S+1:b//S+1]))


def angular_bounds(key,jet,knots,H,fee,n=N):
    L,z=jet['L'],jet['z']
    lt,le=chords(L[0],n)
    le+=jet['le']+sum(map(mass,L[1:]))
    zt,ze=chords(z[0],n)
    ze+=sum(jet['zr'])+sum(map(mass,z[1:]))+up(2*S*PAD)
    ls,ws=[],[]
    for j in range(n):
        minimum=min(lt[j],lt[j+1])-le
        check(minimum>S*F('.218'),'density')
        q=weight(knots,min(zt[j],zt[j+1])-ze,max(zt[j],zt[j+1])+ze)
        ls.append(minimum**2)
        ws.append(q*minimum**2)
    weighted,ordinary=[],[]
    for row in H:
        v,e=chords(row,n)
        a=b=0
        for j in range(n):
            x=max(abs(v[j]),abs(v[j+1]))+e
            a=max(a,up(10000*x,4*ws[j]))
            b=max(b,up(x,4*S*ls[j]))
        weighted.append(a)
        ordinary.append(b)
    for charge,den in ((weighted,F(10000*S**3,min(ws))),
                       (ordinary,F(S**2,min(ls)))):
        charge[0]+=up(fee[0]*den)
        charge.append(up(fee[1]*den))
    return weighted,ordinary


def refits(cuts):
    """Local interpolation at integer amplitudes in units of .0000151."""
    W=basis([F(i) for i in range(0,25,3)])
    n=2048
    g=max(sum(F(prod(max(abs(k-i*n),abs(k+8-i*n)) for i in range(9) if i!=j),
                    n**8*prod(abs(i-j) for i in range(9) if i!=j))
              for j in range(9)) for k in range(0,8*n,8))
    check(g<12,'cardinal norm')
    raw=[cuts[i][1] for i in range(25)]
    check(all(len(row)==193 for row in raw),'refit support')
    error=[]
    for i in range(25):
        a=[sum(x*i**j for j,x in enumerate(col)) for col in zip(*W,strict=True)]
        defect=sum(abs(sum(w*x for w,x in zip(a,row,strict=True))-u)
                   for row,u in zip(zip(*raw[::3],strict=True),raw[i],strict=True))
        error.append(41*g*defect/(1<<104))
    caps=[max(error[i:i+9]) for i in range(0,24,8)]
    check(max(caps)<F('2.20e-22'),'refits')
    return g,caps
