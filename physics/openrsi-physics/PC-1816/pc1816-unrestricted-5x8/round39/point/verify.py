"""Larger anchor test for x >= 16/25, h >= 9/100, G_ww = 1."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parents[2] / 'round38' / 'plane' / 'cover.cpp'
Q = 10**6

# Each strip has w in [left,right]/10000. The remaining pairs give
# closed intervals for r in the same units. The strips may overlap.
STRIPS = (
    (13333,14320, (1200,1500), (1500,2000)),
    (14285,14706, (1285,1500), (1500,2000)),
    (14705,15152, (1323,1410), (1410,1590), (1590,2000)),
    (15151,15385, (1363,1416), (1393,1462), (1439,1539), (1515,1693), (1692,2000)),
    (15384,15504, (1384,1427)),
    (15503,15625, (1395,1438)),
    (15384,15625, (1415,1485), (1461,1563), (1538,1719), (1718,2000)),
)


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def rows():
    boxes = [(a,b,c,d) for a,b,*intervals in STRIPS for c,d in intervals]
    require(all(0 < a < b and 0 < c < d for a,b,c,d in boxes), "bad box")
    require((1+F(9,25))*F(16,25) > F(21,25), "upper r bound")
    # In units of 1/10000 the required w interval is [40000/3,15625].
    lo,hi = F(40000,3),15625
    cuts = sorted({lo,hi} | {j for a,b,_,_ in boxes for j in (a,b) if lo < j < hi})
    for w,W in zip(cuts,cuts[1:]):
        # For this entire strip cover from 9w/100 to 2000.
        end = F(9,100)*w
        for h,H in sorted((c,d) for a,b,c,d in boxes if a <= w and W <= b):
            if h <= end:
                end = max(end,H)
        require(end >= 2000, ("gap",w,W,end))
    print(f"PASS {len(boxes)} boxes cover {len(cuts)-1} strips", flush=True)
    return boxes


def data(box):
    w,W,h,H = [F(j,10000) for j in box]
    # Same unpenalized test as Stage 0 of Round 38.
    values = (w,W,h,H,1+h*h,1+H*H,w*w+h*h,W*W+H*H,
              (1+w)*h,(1+W)*H,W-h*h,0)
    upper = (1,3,5,7,9,10)
    return [(-(-v*Q//1) if i in upper else v*Q//1) for i,v in enumerate(values)]


def main():
    boxes = rows()
    jobs = max(1,int(os.environ.get("JOBS",4)))
    with TemporaryDirectory() as directory:
        exe = Path(directory)/'point'
        subprocess.run([os.getenv('CXX','c++'), '-std=c++17', '-O3', '-DFAST',
                        str(SOURCE), '-o', str(exe)], check=True)

        def check(box):
            p = subprocess.run([exe],input=' '.join(map(str,data(box))),text=True,
                               capture_output=True)
            require(p.returncode == 0, (box,p.stderr))
            count,pure,depth = map(int,p.stdout.split())
            require(count >= 6 and 0 <= pure <= count and 0 <= depth <= 22, ("counts",box))
            return count,pure,depth

        with ThreadPoolExecutor(jobs) as pool:
            counts,pure,depths = zip(*pool.map(check,reversed(boxes)))
    print(f"PASS {sum(counts)} axis leaves, {sum(pure)} pointwise, depth {max(depths)}")
    print("PASS x >= y, x >= 16/25, h >= 9/100 excluded")


if __name__ == '__main__':
    main()
