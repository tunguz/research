"""Exact second-moment obstructions using the nearer and farther companion rays."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from fractions import Fraction
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("latitude23", HERE.parents[1]/"round23/arcs/latitude/verify.py")
latitude = module_from_spec(spec)
spec.loader.exec_module(latitude)
arcs = latitude.arcs
check = arcs.require


def support_corners(anchor, branch, angle, ratio, orientation, flip):
    columns = {}
    for i,t in enumerate(angle):
        for j,r in enumerate(ratio):
            # Common scale for every matrix of this rectangle, including r=0.
            near = branch == 1
            a, b = (r,-100) if near else (100,r)
            if flip:
                b = -b
            columns[i,j] = arcs.lift_columns([
                {anchor: (10000,0)},
                {1-anchor: (100*a,-orientation*t*a), 2: (100*b,orientation*t*b)}])
    return columns


def moment_matrix(m):
    def entry(i,j):
        a,b,l = arcs.COORDS[i]
        c,d,n = arcs.COORDS[j]
        return sum(m[3*k+l][3*q+n][0] for p,k in {(a,b),(b,a)}
                   for r,q in {(c,d),(d,c)} if p==r)
    return [[(entry(i,j),0) for j in range(18)] for i in range(18)]


def character(abc):
    a,b,j = abc
    return tuple(int(k==j)-int(k==a)-int(k==b) for k in (0,1))


def interval(ab):
    return (len(ab)==2 and all(type(x) is int for x in ab) and
            0 <= ab[0] <= ab[1] <= 100)


def verify(path):
    with gzip.open(path,"rt") as f:
        data=json.load(f)
    split = "words" in data
    if split:
        torus = False
        angles = [[0,data["top"]]]*2
        ratios = data["ratios"]
        words = data["words"]
        check(len(ratios)==2 and all(len(pair)==2 for pair in ratios), "four slot ranges")
        check(words and all(len(w)==4 and all(type(v) is int and v in (0,1,2) for v in w)
                            for w in words), "four outcomes per word")
    else:
        torus = data["all_azimuths"]
        check(type(torus) is bool, "azimuth specification")
        bounds = data["bounds"]
        check(len(bounds)==2 and all(len(row)==2 for row in bounds), "two companion planes")
        angles = [b[0] for b in bounds]
        ratios = [[b[1],b[1]] for b in bounds]
        words = [[u,u,v,v] for u,v in product(range(3),repeat=2)]
        if torus:
            check(all(a==[0,100] for a in angles), "full oriented azimuth interval")
    check(all(interval(a) for a in angles) and all(interval(ab) for pair in ratios for ab in pair),
          "ordered hundredth intervals")
    flips = data.get("flips", [[0,0],[0,0]])
    check(len(flips)==2 and all(v in ([0,0],[0,1]) for v in flips) and
          (split or flips==[[0,0],[0,0]]), "opposed transverse slots")
    def decode(row,n):
        check(all(type(x) is int for x in row), "integer payload")
        return arcs.hermitian([(x,0) for x in row],n)
    m=decode(data["M"],9)
    hs=[decode(row,18) for row in data["H"]]
    check(len(hs)==len(words), "one form per word")
    for w,h in zip(words,hs):
        arcs.positive(arcs.restrict(h,arcs.kernel_columns()))
        if torus:
            check(all(h[i][j]==(0,0) for i,a in enumerate(arcs.COORDS)
                      for j,b in enumerate(arcs.COORDS) if character(a)!=character(b)),
                  "torus invariance")
        for anchor in (0,1):
            angle=[0,0] if torus else angles[anchor]
            # The same real form works at the negated phase by complex conjugation.
            slots = set((w[2*anchor+i],tuple(ratios[anchor][i]),flips[anchor][i]) for i in (0,1))
            for branch,ratio,flip in slots:
                if branch==0:
                    arcs.positive(arcs.restrict(h,arcs.anchor_columns(anchor)))
                else:
                    latitude.check_controls(h,support_corners(anchor,branch,angle,ratio,1,flip))
    lifted = moment_matrix(m)
    residual = [[(lifted[i][j][0]-sum(h[i][j][0] for h in hs),0)
                 for j in range(18)] for i in range(18)]
    # A prescribed plane perturbation of size delta costs at most
    # 2 delta ||H|| tr(V) per word. Pay the sum from the moment residual.
    norm_sum = sum(max(sum(abs(x)+abs(y) for x,y in row) for row in h) for h in hs)
    denom = 8000 if split else (12000 if torus else 15000)
    stable = [[(denom*residual[i][j][0]-(2*norm_sum if i==j else 0),0)
               for j in range(18)] for i in range(18)]
    arcs.positive(stable)
    partial_trace_negative = [[(-sum(m[3*k+i][3*k+j][0] for k in range(3)),0)
                               for j in range(3)] for i in range(3)]
    arcs.positive(partial_trace_negative)
    return angles,ratios,torus,split,flips


def main():
    files=sorted((HERE/"certificates").glob("*.json.gz"))
    check(files,"nonempty set of certificates")
    disks=[]
    boxes=[]
    for path in files:
        angles,ratios,torus,split,flips=verify(path)
        if torus:
            check(all(pair[0]==pair[1] and pair[0][0]==0 for pair in ratios), "azimuth sector")
            disks.append(tuple(sorted(pair[0][1] for pair in ratios)))
        if split and flips==[[0,0],[0,0]] and all(a[0]==0 and a[1]>=10 for a in angles):
            boxes.append(ratios)
        print(f"PASS {path.name}",flush=True)
    # Sort p<=q. Cover the disk p²+q²<=4/9 by solid maximum-slope rectangles.
    for k in range(100):
        check(Fraction(2*k*k,10000)>Fraction(4,9) or
              any(p>=k+1 and Fraction(k*k+q*q,10000)>=Fraction(4,9) for p,q in disks),
              f"uncovered azimuth-independent disk slice {k}")
    print("PASS all azimuths on the maximum-slope disk of radius 2/3")
    # Each coordinate spans four closed quarter intervals. Reordering the slots
    # within either plane and exchanging the two planes preserve the theorem.
    cells=list(product(range(4),repeat=4))
    def matches(cell):
        pairs=[cell[:2],cell[2:]]
        for bounds in boxes:
            for perm in (pairs,pairs[::-1]):
                if all(any(all(lo<=25*i and 25*(i+1)<=hi for i,(lo,hi) in zip(order,b))
                           for order in (r,r[::-1])) for r,b in zip(perm,bounds)):
                    return True
        return False
    count=sum(map(matches,cells))
    check(count==256, "full closed slope cube")
    print(f"PASS {count}/256 closed slope cells at projected separations <= 4 atan(1/10)")


if __name__=="__main__":
    main()
