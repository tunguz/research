"""Exact H51 geometry for the real Peres and icosahedral seeds of round eleven."""
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "geometry"))
from f3_geometry import (S, Z, O, one, zero, num, plus, mul, scale, conj, perp, inner, outer, COEFF)

WORDS = list(product(range(3),repeat=6))
LOOKUP = {w:i for i,w in enumerate(WORDS)}
PAIRS = list(combinations(range(18),2))
WORD_RAYS = [frozenset(3*k+a for k,a in enumerate(w)) for w in WORDS]
WORD_LINES = [sum(1<<g for g,(i,j) in enumerate(PAIRS) if i in rs or j in rs) for rs in WORD_RAYS]
def indices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask ^= bit

def eligible(a,b):
    return list(indices(WORD_LINES[a]&WORD_LINES[b])),sorted(WORD_RAYS[a]&WORD_RAYS[b])

def all_columns(lines,planes):
    return lines + [153+p*len(COEFF)+k for p in planes for k in range(len(COEFF))]

# Each fixed seed has the order-five cyclic shift and conjugation. For Peres,
# a diagonal sign flip also exchanges the last two columns. In the p1 orientation
# swapping coordinate rows 0 and 2 preserves the seed up to signs and reverses D.
def word_maps(seed):
    maps=[]
    for shift in range(5):
        for reverse in (1,-1):
            for column_flip in ((False,True) if seed in (3,5) else (False,)):
                for axis_flip in ((False,True) if seed==5 else (False,)):
                    def transform(w):
                        head=2-w[0] if axis_flip else w[0]
                        tail=w[1:]
                        return (head,)+tuple((3-x if column_flip and x else x) for x in
                          (tail[(reverse*i+shift)%5] for i in range(5)))
                    maps.append([LOOKUP[transform(w)] for w in WORDS])
    return maps

@lru_cache(None)
def orbits(seed):
    maps=word_maps(seed)
    seen=set();orb=[]
    for a in range(729):
        for b in range(a,729):
            if (a,b) in seen:continue
            items=sorted({tuple(sorted((m[a],m[b]))) for m in maps})
            seen.update(items);orb.append(((a,b),items))
    return orb

def integer_seeds(seed,one,two,sqrt2,sqrt5):
    if seed==2:
        x=one-sqrt5;y=one+sqrt5
        return [[two,x,y],[y,two,x],[x,y,two]]
    rows=[[sqrt2,one,one],[sqrt2,-one,-one],[one-one,sqrt2,-sqrt2]]
    return rows if seed==3 else rows[1:]+rows[:1]

def check_seed_identities():
    """Exact signed permutations for the orbit reductions and the three transferred maxima."""
    def transform(a,rows,cols,sign_rows=(1,1,1),sign_cols=(1,1,1)):
        return [[sign_rows[i]*sign_cols[j]*a[rows[i]][cols[j]] for j in range(3)] for i in range(3)]
    # Every matrix entry below is affine in its one radical. Evaluation at two
    # distinct rational indeterminates establishes each coordinate identity.
    identity=(0,1,2);reverse=(2,1,0);swap=(0,2,1)
    for t in (0,1):
        ico=integer_seeds(2,1,2,t,t)
        per=integer_seeds(3,1,2,t,t)
        per1=integer_seeds(5,1,2,t,t)
        identities=(
            (ico[1:]+ico[:1],transform(ico,identity,(2,0,1))),
            (ico[2:]+ico[:2],transform(ico,identity,(1,2,0))),
            (per[2:]+per[:2],transform(per,reverse,swap,sign_cols=(1,-1,-1))),
            (per,transform(per,identity,swap,sign_rows=(1,1,-1))),
            (per1,transform(per1,identity,swap,sign_rows=(1,-1,1))),
            (per1,transform(per1,reverse,identity,sign_rows=(1,-1,1),sign_cols=(1,-1,-1))),
        )
        if any(a!=b for a,b in identities):raise ValueError("seed relabelling failed")

@lru_cache(None)
def geometry(seed):
    zc=(num(5).sqrt()-one)/num(4)
    z5=zc,(one-zc*zc).sqrt()
    powers=[O]
    for k in range(4):powers.append(mul(powers[-1],z5))
    rays=[tuple(O if i==j else Z for i in range(3)) for j in range(3)]
    U=integer_seeds(seed,one,num(2),num(2).sqrt(),num(5).sqrt())
    for k in range(5):
        for j in range(3):
            rays.append(tuple(mul((U[i][j],zero),powers[(i*k)%5]) for i in range(3)))
    lines=[perp(rays[i],rays[j]) for i,j in PAIRS]
    # The other two columns of the same ONB are orthogonal and equal length.
    planes=[tuple(rays[3*(j//3)+((j+i)%3)] for i in (1,2)) for j in range(18)]
    return rays,lines,planes

def plane_ray(pair,d,a,b):
    p,q=pair
    u,v=scale((num(d),zero),p),scale((num(a),num(b)),q)
    return tuple(plus(x,y) for x,y in zip(u,v))

@lru_cache(None)
def columns(seed):
    _,lines,planes=geometry(seed)
    return [outer(l) for l in lines]+[outer(plane_ray(pair,*c)) for pair in planes for c in COEFF]
