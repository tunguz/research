"""A lower bound on |G_uv| near the Round 41 test point, with G_ww=1."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from round38.moment.verify import cover, require, scale, supports, traces

# The diagonal and coupling cuts are in thousandths. The cap radii are
# in hundredths, one per plane, with common diagonal 56/100.
DIAGONAL = (590,600,610)
COUPLING = (75,83,92,100)
RADII = (((18,21),(20,21),(21,21)), ((17,23),(19,23),(20,23)))
C = F(1,20)


def rows():
    require(DIAGONAL[0] == 590 and DIAGONAL[-1] == 610, "diagonal limits")
    require(COUPLING[0] == 75 and COUPLING[-1] == 100, "coupling limits")
    for i,(x,X) in enumerate(zip(DIAGONAL,DIAGONAL[1:])):
        for j,(h,H) in enumerate(zip(COUPLING,COUPLING[1:])):
            require(x < X and h < H, "ordered cuts")
            z,t = RADII[i][j]
            # Order x >= y, hence y is at most this slab's upper bound X.
            yield (x,X,590,X,h,H,75,100), (56,z,56,t)


def bounds(cell):
    x,X,y,Y,h,H,g,G = (F(j,1000) for j in cell)
    upper = X*Y-x*g*g-y*h*h+2*H*G*C
    lower = x*y-C*C-X*G*G-Y*H*H-2*H*G*C
    require(0 < lower <= upper, "determinant interval")
    r = scale(upper)
    det_min = lower*r**3
    require(0 < det_min <= upper*r**3 <= 300, "determinant normalization")
    x,X,y,Y,h,H,g,G,c = (a*r for a in (x,X,y,Y,h,H,g,G,C))
    L,B = r*r+h*h+g*g,r*r+H*H+G*G

    def plane(x,X,h,H,G):
        U,A = x*x+h*h,X*X+c*c+H*H
        E = G*c
        J0,J1 = (x+r)*h-E,(X+r)*H+E
        return x,r,U,L,A,B,h,H,E,J0,J1

    u,v = plane(x,X,h,H,G),plane(y,Y,g,G,H)
    joint = dict(diag=(X,Y,r),offdiag=(h,H,0,G,c),diag2=(u[4],v[4],L),
                 offdiag2=(u[9],u[10],u[8],v[10],(X+Y)*c+H*G))
    params = dict(x=x,X=X,y=y,Y=Y,w=r,W=r,c=c,h=H,g=G,
                  d0=x*r-H*H,d1=X*r-h*h,m=r*c+H*G,n0=max(0,x*g-c*H),
                  n1=X*G+c*H,g0=g,det_min=det_min)
    return u,v,joint,params


def check(exe,item):
    cell,caps = item
    u,_,joint,params = bounds(cell)
    local = cover(exe,u,caps[:2])[0]
    for g,G in zip(COUPLING,COUPLING[1:]):
        v = bounds(cell[:6]+(g,G))[1]
        local += cover(exe,v,caps[2:])[0]
    axial = supports(caps,**params)
    extra = traces(caps,**joint)
    leaves,pure = cover(exe,u,extra=extra,rows=axial)
    return local,leaves,pure


def main():
    # Maximum-coordinate radius around (3/5,3/5,2/23,2/23,0,0).
    e = F(1,100)
    require(F(75,1000) <= F(2,23)-e and F(2,23)+e <= F(1,10), "coupling radius")
    require(2*e*e <= C*C, "complex radius")
    items = list(rows())
    jobs = max(1,int(os.environ.get("JOBS",4)))
    with TemporaryDirectory() as path:
        exe = Path(path)/'point'
        subprocess.run([os.getenv('CXX','c++'),'-std=c++17','-O3','-DFAST',
                        str(ROOT/'round39'/'cover.cpp'),'-o',str(exe)],check=True)
        with ThreadPoolExecutor(jobs) as pool:
            counts = list(pool.map(lambda item:check(exe,item),items))
    local,leaves,pure = map(sum,zip(*counts))
    print(f"PASS {len(items)} boxes, {local} local leaves, {leaves} final leaves ({pure} pointwise)")
    print("PASS  .59 <= x,y <= .61 and .075 <= h,g <= .10 require |c| > 1/20")


if __name__ == '__main__':
    main()
