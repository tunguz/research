"""Exact free-outcome test for two mutually unbiased companion pairs."""
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, isqrt, lcm
from pathlib import Path

from verify import adjoint, check, multiply, unpack

SCALE=1<<15
BANDS=32
ONE=(SCALE,SCALE)
TWO=(2*SCALE,2*SCALE)


def plus(a,b):
    return a[0]+b[0],a[1]+b[1]


def minus(a):
    return -a[1],-a[0]


def times(a,b):
    p=[x*y for x,y in product(a,b)]
    return min(p)//SCALE,-(-max(p)//SCALE)


def square(a):
    m=max(0,a[0],-a[1])
    return m*m//SCALE,-(-max(x*x for x in a)//SCALE)


def collocation_inverse():
    # Clear all denominators after inverting the degree-six Bernstein
    # collocation matrix on 0,1/6,...,1. A common scale cancels later.
    rows=[[Q(comb(6,j)*i**j*(6-i)**(6-j),6**6) for j in range(7)]
          +[Q(j==i) for j in range(7)] for i in range(7)]
    for j in range(7):
        pivot=next(i for i in range(j,7) if rows[i][j])
        rows[pivot],rows[j]=rows[j],rows[pivot]
        diag=rows[j][j]
        rows[j]=[z/diag for z in rows[j]]
        for i in range(7):
            if i!=j:
                a=rows[i][j]
                rows[i]=[z-a*w for z,w in zip(rows[i],rows[j])]
    scale=lcm(*(v.denominator for row in rows for v in row[7:]))
    return [[int(v*scale) for v in row[7:]] for row in rows]


def initial(entry):
    ch,m=unpack(entry)
    # At slope one the first, second and third columns are u and the
    # selected real and imaginary equatorial companion rays.
    u=[[(1,0),((-1 if ch>=2 else 1),0),((1,0) if ch%2==0 else (0,1))],
       [(0,0),(1,0),((0,1) if ch%2==0 else (1,0))],
       [(1,0),(0,0),(0,0)]]
    h=multiply(multiply(u,m),adjoint(u))
    norm=max(sum(abs(x)+abs(y) for x,y in row) for row in h)
    return h,norm


def coefficients(form,j,n):
    h0,norm=form
    d=(n,n,j)
    h=[[tuple(z*d[a]*d[b]*50000 for z in h0[a][b]) for b in range(3)] for a in range(3)]
    trace=sum(h[a][a][0] for a in range(3))
    shift=6*norm*n*n
    hh=multiply(h,h)
    sigma2=(trace*trace-sum(hh[a][a][0] for a in range(3)))//2
    for a,b in product(range(3),repeat=2):
        x,y=hh[a][b]
        scalar=(sigma2+shift*trace+shift*shift) if a==b else 0
        hh[a][b]=(x+shift*h[a][b][0]+scalar,y+shift*h[a][b][1])
    # x=(1-s*t,y,s+t); W maps (1,y,t) to x.
    w=[[(v,0) for v in row] for row in [(n,0,-j),(0,n,0),(j,0,n)]]
    q=multiply(multiply(adjoint(w),hh),w)
    return [q[i][i][0] for i in range(3)]+[v for i,k in [(0,1),(0,2),(1,2)] for v in q[i][k]],trace+shift


def get_bounds(forms,band,inv):
    mats=[]
    for form in forms:
        points=[coefficients(form,(864+11*band)*6+11*i,19200) for i in range(7)]
        # The trace is affine in s^2. The shift and sample denominators stay fixed.
        if max(points[0][1],points[-1][1])>=0:
            continue
        pts=[p for p,_ in points]
        controls=[[sum(row[i]*pts[i][j] for i in range(7)) for j in range(9)] for row in inv]
        scale=max(abs(x) for row in controls for x in row)
        if not scale: continue
        mats.append([(min(v)*SCALE//scale,-(-max(v)*SCALE//scale)) for v in zip(*controls)])
    return mats


def excluded(box,s,mats):
    y,re,im=box
    rr=plus(square(re),square(im))
    d=plus(ONE,square(s))
    yy=square(y)
    if rr[0]>2*SCALE or plus(yy,times(d,rr))[0]>2*d[1]:
        return True
    z=plus(square(plus(s,re)),square(im))
    root=(isqrt(SCALE*z[0]),isqrt(SCALE*z[1])+1)
    lhs=times(d,plus(plus(d,z),times(times(TWO,s),root)))
    total=plus(times(d,plus(ONE,rr)),yy)
    if lhs[0]*2000*SCALE>(2000*SCALE+d[1])*total[1]:
        return True
    for m in mats:
        base=plus(plus(m[0],times(m[1],yy)),times(m[2],rr))
        base=plus(base,times(TWO,plus(times(m[5],re),minus(times(m[6],im)))))
        br=plus(m[3],plus(times(m[7],re),minus(times(m[8],im))))
        bi=plus(minus(m[4]),plus(times(m[7],im),times(m[8],re)))
        radial=isqrt(2*SCALE*(square(br)[0]+square(bi)[0]))
        if base[0]+y[0]*radial//SCALE>0:
            return True
    return False


def verify_band(s,mats):
    leaves=0
    def visit(box,depth):
        nonlocal leaves
        if excluded(box,s,mats):
            leaves+=1
            return
        j=max(range(3),key=lambda j:box[j][1]-box[j][0])
        lo,hi=box[j];mid=(lo+hi)//2
        check(lo<mid<hi and depth<48,"unresolved free-ray box")
        for sub in [(lo,mid),(mid,hi)]:
            visit(box[:j]+[sub]+box[j+1:],depth+1)
    visit([(0,2*SCALE),(-3*SCALE//2,3*SCALE//2),(0,3*SCALE//2)],0)
    return leaves


def main():
    data=json.loads(Path(__file__).with_name("low_overlap.json").read_text())
    forms=list(map(initial,data["forms"]));inverse=collocation_inverse()
    total=0
    for band in range(BANDS):
        s=((864+11*band)*SCALE//3200,-(-(875+11*band)*SCALE//3200))
        total+=verify_band(s,get_bounds(forms,band,inverse))
    check(Q(864,3200)==Q(27,100) and Q(864+32*11,3200)**2>Q(1,7),"chart endpoints")
    check(Q(12*6,150000)<Q(1,2000) and Q(1,150000)<Q(1,120000),"three-ray transfer")
    check(total==16319,"unexpected free-ray partition")
    print(f"Mutually unbiased companion pairs: every fifth basis and overlap excluded; {total} closed boxes.")


if __name__=="__main__":
    main()
