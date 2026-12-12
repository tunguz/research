"""Variable-determinant coherence bound at every spectrum for perpendicular type 3."""
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from fractions import Fraction as F
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from round38.moment.verify import cover, require, scale, supports, traces

# All thresholds below are exact. Cuts are thousandths and radii hundredths.
DIAGONAL = (558,570,585,600,610)
COUPLING = (58,68,78,88,100)
C = F(11,200)
RADII = (((18,24),(22,24),(24,24),(24,24)),
         ((18,24),(22,24),(22,24),(24,24)),
         ((18,26),(22,26),(22,26),(24,26)),
         ((18,26),(22,26),(22,26),(24,26)))
CAPS = ((30,0), (39,0), (45,0), (51,0), (55,0), (33,9),
        (40,10), (44,12), (48,14), (38,18), (45,19), (50,21))


def rows():
    require(DIAGONAL[0] == 558 and DIAGONAL[-1] == 610, "diagonal limits")
    require(COUPLING[0] == 58 and COUPLING[-1] == 100, "coupling limits")
    for i,(x,X) in enumerate(zip(DIAGONAL,DIAGONAL[1:])):
        for j,(h,H) in enumerate(zip(COUPLING,COUPLING[1:])):
            require(x < X and h < H, "ordered cuts")
            z,t = RADII[i][j]
            # Exchange anchors to have x >= y.
            yield (x,X,558,X,h,H,58,100), (56,z,56,t)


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


def pieces(cell,side,n):
    i = 4+2*side
    a,b = cell[i:i+2]
    require(1 <= n <= b-a, "piece count")
    cuts = [a+(b-a)*j//n for j in range(n+1)]
    for u,v in zip(cuts,cuts[1:]):
        yield cell[:i]+(u,v)+cell[i+2:]


def check(exe,item):
    cell,caps = item
    local = 0
    for side,n in enumerate((2,6)):
        cap = caps[2*side:2*side+2]
        for piece in pieces(cell,side,n):
            local += cover(exe,bounds(piece)[side],cap)[0]

    u,_,joint,params = bounds(cell)
    common = supports(caps,**params)
    extra = traces(caps,**joint)
    # The projected plane can have a better cap on a particular pair
    # of axis patches. Its conditional rows require the same other cap.
    layers = []
    for a,z in CAPS:
        try:
            rows = supports((a,z,*caps[2:]),**params)
        except ArithmeticError:
            continue
        layers.append([(a,z,len(rows)),*rows])
    require(layers, "no conditional rows")
    payload = [(len(common),),*common,(len(layers),)]
    for group in layers:
        payload.extend(group)
    leaves,pure = cover(exe,u,extra=extra,rows=payload)
    return local,leaves,pure


def main():
    e = F(1,50)
    x,h,c = F(11,19),F(3,38),F(1,38)
    require(F(558,1000) <= x-e and x+e <= F(61,100), "diagonal radius")
    require(F(58,1000) <= h-e and h+e <= F(1,10), "coupling radius")
    require((c+e)**2+e**2 <= C*C, "complex radius")
    items = sorted(rows(), key=lambda item:item[0][4])
    jobs = max(1,int(os.environ.get("JOBS",4)))
    with TemporaryDirectory() as path:
        exe = Path(path)/'point'
        subprocess.run([os.getenv('CXX','c++'),'-std=c++17','-O3','-DFAST',
                        str(ROOT/'round41'/'main'/'cover.cpp'),'-o',str(exe)],check=True)
        with ProcessPoolExecutor(jobs) as pool:
            counts = list(pool.map(partial(check,exe),items))
    local,leaves,pure = map(sum,zip(*counts))
    print(f"PASS {len(items)} boxes, {local} local leaves, {leaves} final leaves ({pure} pointwise)")
    print("PASS  .558 <= x,y <= .61 and .058 <= h,g <= .10 require |c| > 11/200")


if __name__ == '__main__':
    main()
