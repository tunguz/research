"""A uniform small-coupling exclusion for perpendicular type 3, G_ww = 1."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE.parents[1] / "round37"))
from supports import require, supports
from traces import traces

Q = 10**6
DELTA = F(1, 500)


def root(a, high=False):
    return F(isqrt(a.numerator*Q*Q//a.denominator) + int(high), Q)


def scale(a):
    lo, hi = 0, 20*Q
    require(a*hi**3 > 300*Q**3, "scale exceeds guard")
    while hi-lo > 1:
        j = (hi+lo)//2
        if a*j**3 <= 300*Q**3:
            lo = j
        else:
            hi = j
    return F(lo, Q)


def table():
    items = []
    domain = ((470,800), (280,800), (0,460))
    cuts = [set(interval) for interval in domain]
    for line in (HERE/"cells.txt").read_text().splitlines():
        row = tuple(map(int, line.split()))
        require(len(row) == 10, "wrong table row length")
        label, caps = row[:6], row[6:]
        for axis, (a,b) in enumerate(domain):
            j, k = label[2*axis:2*axis+2]
            require(a <= j < k <= b, "cell out of bounds")
            cuts[axis].update((j,k))
        a,z,b,t = caps
        require(0 < a < 100 and 0 < b < 100 and 0 <= z <= 100 and 0 <= t <= 100,
                "invalid caps")
        items.append((label,caps))
    grid = [list(zip(sorted(v),sorted(v)[1:])) for v in cuts]
    count = 0
    for x,X in grid[0]:
        for y,Y in grid[1]:
            if y >= X or X+Y <= 940 or x*x >= 880*Y:
                continue
            for e,E in grid[2]:
                require(any(i <= x and X <= I and j <= y and Y <= J and k <= e and E <= K
                            for (i,I,j,J,k,K), _ in items),
                        ("gap",x,X,y,Y,e,E))
                count += 1
    require(count > 0, "empty table")
    print(f"Covered {count} elementary boxes with {len(items)} rows", flush=True)
    return items


def bounds(label):
    x,X,y,Y,e,E = (F(q,1000) for q in label)
    h = DELTA
    r = scale(X*Y*(1-e*e))
    c0,c = root(e*e*x*y),root(E*E*X*Y,True)
    det_min = (x*y*(1-E*E)-h*h*(X+Y+2*c))*r**3
    require(0 < det_min <= 300, "nonpositive determinant bound")
    x,X,y,Y,c0,c,h = [a*r for a in (x,X,y,Y,c0,c,h)]
    L,B = r*r,r*r+2*h*h

    def plane(x,X):
        U = x*x+c0*c0
        A = X*X+c*c+h*h
        E = h*c
        J0,J1 = -E,(X+r)*h+E
        return (x,r,U,L,A,B,0,h,E,J0,J1)

    u,v = plane(x,X),plane(y,Y)
    joint = dict(diag=(X,Y,r), offdiag=(0,h,0,h,c), diag2=(u[4],v[4],L),
                 offdiag2=(u[9],u[10],u[8],v[10],(X+Y)*c+h*h))
    params = dict(x=x,X=X,y=y,Y=Y,w=r,W=r,c=c,h=h,g=h,
                  d0=x*r-h*h,d1=X*r,m=r*c+h*h,n0=0,n1=(X+c)*h,det_min=det_min)
    return u,v,joint,params


def cover(exe,plane,cap=(0,0),extra=(),rows=()):
    upper = (1,4,5,7,8,10)
    data = [-(-q*Q//1) if i in upper else q*Q//1 for i,q in enumerate(plane)]
    data.extend([0]*4 + [cap[0],cap[1]+len(extra)])
    data.extend(j for row in (*extra,*rows) for j in row)
    proc = subprocess.run([exe],input=' '.join(map(str,data)),text=True,capture_output=True)
    require(proc.returncode == 0, (data[:17],proc.stderr))
    leaves, pure, depth = map(int,proc.stdout.split())
    require(leaves >= 6 and 0 <= pure <= leaves and 0 <= depth <= 22, "invalid cover")
    return leaves,pure


def local(exe,plane,a,z):
    if z:
        return cover(exe,plane,(a,z))[0]
    # The two-arc lemma supplies an ordinary form at this radius if a
    # companion has squared slope >= a/100. Its traces give a contradiction.
    P = F(25,a)
    R = root(P,True)
    x,_,U,_,_,_,_,j,_,_,J = plane
    require(P >= F(1,2) and x > 2*R*j and (x-2*R*j)*(U-2*R*J) > 300*P,
            "arc bound failed")
    return 0


def direct(label,caps):
    x,X,y,Y,e,E = (F(q,1000) for q in label)
    h = DELTA
    a,z,b,t = (F(q,100) for q in caps)
    A,B = a*(1+t*t/b), b*(1+z*z/a)
    D = (a+b-a*b)*(1+z*z/a+t*t/b)
    c = root(E*E*X*Y,True)
    T = 1-X*A-Y*B-2*h*(z+t)-2*c*z*t
    S = (1-A*(X*X+h*h)-B*(Y*Y+h*h)-2*z*h*(1+X+c)
         -2*t*h*(1+Y+c)-2*z*t*((X+Y)*c+h*h))
    return T > 0 and all(T*S-D*X*Y+(D-T*(A+B))*u > 0 for u in (e*e*x*y,c*c))


def check(exe,item):
    label,caps = item
    u,v,j,p = bounds(label)
    left = local(exe,u,*caps[:2])
    right = local(exe,v,*caps[2:])
    if direct(label,caps):
        return left+right,1,0,0
    rows = supports(caps,**p)
    leaves,pure = cover(exe,u,extra=traces(caps,**j),rows=rows)
    return left+right,0,leaves,pure


def main():
    items = table()
    workers = max(1,int(os.getenv("JOBS",min(8,os.cpu_count() or 1))))
    with TemporaryDirectory() as d:
        exe = Path(d)/"cover"
        subprocess.run([os.getenv("CXX","c++"), "-O3", "-std=c++17",
                        str(HERE/"cover.cpp"), "-o", str(exe)],check=True)
        with ThreadPoolExecutor(workers) as pool:
            results = list(pool.map(lambda item:check(exe,item),items))
    local_count,direct_count,total,pure = map(sum,zip(*results))
    print(f"Local leaves {local_count}, direct joint traces {direct_count}, "
          f"final leaves {total}, including {pure} fifth sphere tests")
    print("PASS  max(|G_uw|,|G_vw|) <= 1/500 excluded for G_ww = 1")


if __name__ == "__main__":
    main()
