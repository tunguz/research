"""Two orientation-free marginal inequalities via a projected qubit cover."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
Q = 10**6
R, K = F(21,25), F(2,5)
LIMITS = ((400,1334,0,400), (1250,2300,0,600), (1250,2300,200,600))


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def bounds(row):
    stage, *coords = row
    w,W,h,H = [F(j,1000) for j in coords]
    if stage == 0:
        Y, cost, penalty = F(1), W-h*h, F(0)
    else:
        # Under failure of the second inequality only.
        b = 5 if stage == 1 else 9
        Y = min(3*W/4, (1+b*H**2)/(R*w-K*F(17,81)))
        cost = (1+b*H**2)*(1-h**2/W)/R
        penalty = F(477,1000)
    if (1+w)*(4*h*h+max(0,1-W)**2) > Y*(W-h*h) or 1+Y < F(16,17)*w:
        return None
    if stage:
        require(penalty >= K/R and (w-H**2) >= penalty*(w+H),
                ("penalty",row))
    values=(w,W,h,H,1+h**2,1+H**2,w*w+h*h,W*W+H*H,(1+w)*h,(1+W)*H,cost,penalty)
    return [(-(-v*Q//1) if i in (1,3,5,7,9,10,11) else v*Q//1)
            for i,v in enumerate(values)]


def data():
    require(F(5,2)-1-F(2,5)>1, "large anchor limit")
    require(F(LIMITS[0][0],1000)<=F(2,5) and F(4,3)<=F(LIMITS[0][1],1000), "first range")
    require(F(4,3)/(5+4*F(4,3)) < F(2,5)**2, "first coupling bound")
    a=F(11,25)
    require(1/a < F(23,10) and F(16,17)-a > F(1,2), "small anchor endpoints")
    require(2*a*a+5*a/(4*(1+a))+K*a*F(17,81)<R, "small anchor inequality")
    W=F(23,10)
    require(3*W*W/(16*(1+W)+3*W)<F(3,5)**2, "second coupling bound")
    rows = set()
    for line in (HERE/'cells.txt').read_text().splitlines():
        row=tuple(map(int,line.split()))
        stage,a,b,c,d=row
        require(stage in (0,1,2) and row not in rows, "bad row")
        lo,hi,bot,top=LIMITS[stage]
        require(lo<=a<b<=hi and bot<=c<d<=top, "out of bounds")
        rows.add(row)
    for stage,(lo,hi,bot,top) in enumerate(LIMITS):
        group=[cell[1:] for cell in rows if cell[0]==stage]
        def cuts(l,r,k):
            pts=sorted(({l,r,550} if k==2 and stage else {l,r})|{q[j] for q in group for j in (k,k+1)})
            return list(zip(pts,pts[1:]))
        covered=empty=0
        for (a,b),(c,d) in product(cuts(lo,hi,0),cuts(bot,top,2)):
            if any(i<=a<b<=j and k<=c<d<=l for i,j,k,l in group):
                covered+=1
            else:
                gap=(stage,a,b,c,d)
                require(bounds(gap) is None, ("gap",gap))
                empty+=1
        print(f"PASS stage {stage}, {covered} elementary rectangles covered, {empty} empty",flush=True)
    boxes = [(q,bounds(q)) for q in sorted(rows, reverse=True)]
    require(all(b is not None for _,b in boxes), "empty archived cell")
    return boxes


def main():
    boxes=data()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"cover"
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-DFAST',
                        str(HERE/'cover.cpp'),'-o',str(exe)], check=True)
        def run(item):
            row,values=item
            p=subprocess.run([exe],input=' '.join(map(str,values)),text=True,capture_output=True)
            require(p.returncode==0, (row,p.stderr))
            count,pure,depth=map(int,p.stdout.split())
            require(0<=pure<=count and count>=6 and 0<=depth<=22,("counts",row))
            return row[0],count,pure,depth
        with ThreadPoolExecutor(int(os.environ.get("JOBS","8"))) as pool:
            stats=list(pool.map(run,boxes))
    for stage in (0,1,2):
        part=[v for v in stats if v[0]==stage]
        print(f"PASS stage {stage}, {len(part)} cells, {sum(v[1] for v in part)} axis pairs, "
              f"{sum(v[2] for v in part)} pointwise, depth {max(v[3] for v in part)}")
    print("PASS x < 3/4 and x^2 + 5h^2 + (2/5)|c|^2 < (21/25)y in either orientation")
    print("PASS coefficient 9 when x >= 11/25 and h >= x/5")


if __name__ == '__main__':
    main()
