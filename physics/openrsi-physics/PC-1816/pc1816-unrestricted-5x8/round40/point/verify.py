"""All spectra, arbitrary companion bases. Exclude 8x + 20h >= 7 when x >= y."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / 'round38' / 'plane' / 'cover.cpp'
Q = 10**6


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def threshold(w):
    return (7*w-8)/20


def rows():
    # x >= y, x+y > 16/17, x < 3/4. Thus the coefficient-9 bound
    # applies whenever r >= 1/5. For w >= 15/8 its violation follows
    # from the threshold by monotonicity of a quadratic.
    require(F(8,17) > F(11,25), "anchor threshold")
    lo,hi = F(4,3), F(15,8)
    J = threshold(hi)
    require(J > F(1,5) and 1+9*J*J > F(21,25)*hi and
            18*J*F(7,20) > F(21,25), "upper w bound")

    boxes = [tuple(F(int(v),10000) for v in line.split())
             for line in (HERE/'cells.txt').read_text().splitlines()]
    require(all(0 < a < b and 0 < c < d for a,b,c,d in boxes), "bad box")
    cuts = sorted({lo,hi} | {j for a,b,_,_ in boxes for j in (a,b) if lo < j < hi})
    for w,W in zip(cuts,cuts[1:]):
        end = threshold(w)
        for h,H in sorted((c,d) for a,b,c,d in boxes if a <= w and W <= b):
            if h <= end:
                end = max(end,H)
        require(end >= F(1,5) and 1+9*end**2 >= F(21,25)*W, ("gap",w,W,end))
    print(f"PASS {len(boxes)} boxes cover {len(cuts)-1} strips", flush=True)
    return boxes


def data(box):
    w,W,h,H = box
    # Unpenalized plane test of Round 38 with Y <= 1.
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
            counts,pure,depths = zip(*pool.map(check,boxes))
    print(f"PASS {sum(counts)} axis leaves, {sum(pure)} pointwise, depth {max(depths)}")
    print("PASS x >= y, 8x + 20h >= 7 excluded")


if __name__ == '__main__':
    main()
