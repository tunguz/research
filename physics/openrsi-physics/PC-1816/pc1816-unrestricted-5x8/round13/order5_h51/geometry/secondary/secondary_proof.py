"""Check ten additional pair-cone certificates for the real CKM grid."""
from functools import lru_cache
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from secondary_geometry import atom, row_for, table
from f3_geometry import COEFF
from verify_f3 import solve_positive, require

PAIRS=list(combinations(range(18),2))

def proth_primes():
    for multiple in range(1,10000,2):
        odd=5*multiple
        p=odd*(1<<112)+1
        # Proth's criterion applies since odd < 2^112.
        if not any(pow(a,(p-1)//2,p)==p-1 for a in (2,3,5,7,11,13)):
            continue
        for g in range(2,300):
            z=pow(g,(p-1)//20,p)
            if pow(z,20,p)==1 and pow(z,10,p)!=1 and pow(z,4,p)!=1:
                yield p,z
                break

def span_mod(cols,target,p):
    pivots={}
    for j,col in enumerate([*cols,target]):
        row=[x%p for x in col]
        for i in range(9):
            x=row[i]
            if not x:continue
            if i not in pivots:
                if j==len(cols):return False
                inv=pow(x,-1,p)
                pivots[i]=[y*inv%p for y in row]
                break
            pivot=pivots[i]
            for k in range(i,9):
                row[k]=(row[k]-x*pivot[k])%p
    return True

def finite_cols(seed,M,p,z,ids):
    def rays(u):
        pure=[tuple(M*int(i==j) for j in range(3)) for i in range(3)]
        return pure+[tuple(seed[r][j]*pow(u,4*k*r,p)%p for r in range(3)) for k in range(5) for j in range(3)]
    r,rb=rays(z),rays(pow(z,-1,p))
    ii=pow(z,5,p)
    def cross(v,w):
        return [(v[i]*w[j]-v[j]*w[i])%p for i,j in ((1,2),(2,0),(0,1))]
    for id_ in ids:
        if id_<153:
            a,b=PAIRS[id_]
            v,w=cross(rb[a],rb[b]),cross(r[a],r[b])
        else:
            j,k=divmod(id_-153,len(COEFF))
            d,a,b=COEFF[k]
            l,h=[v for v in range(3*(j//3),3*(j//3+1)) if v!=j]
            v=[(d*x+(a+b*ii)*y)%p for x,y in zip(r[l],r[h])]
            w=[(d*x+(a-b*ii)*y)%p for x,y in zip(rb[l],rb[h])]
        col=[2*x*y%p for x,y in zip(v,w)]
        for i,j in combinations(range(3),2):
            x,y=v[i]*w[j],v[j]*w[i]
            col.extend(((x+y)%p,(y-x)*ii%p))
        yield col

@lru_cache(None)
def check_span(idx,ids,target):
    if len(ids)>=9 or not all(type(v) is int for v in ids):
        raise ValueError("expected short support from basic generators")
    U=table(idx)[2]
    M=lcm(*(q.denominator for row in U for q in row))
    seed=[[int(M*q) for q in row] for row in U]
    require(all(abs(x)<=M for row in seed for x in row) and M>=3,"bad CKM integer scale")
    bound=sum(map(abs,target))*(216*M**4)**len(ids)
    modulus=1
    for p,u in proth_primes():
        for k in (1,3,7,9,11,13,17,19):
            c=list(finite_cols(seed,M,p,pow(u,k,p),ids))
            require(span_mod(c,target,p),"target outside sparse algebraic span")
        modulus*=p
        if modulus>bound:return True
    raise ValueError("insufficient product of primes")

def word(code):
    return [3*i+(code//(3**(5-i)))%3 for i in range(6)]

def rotated(code):
    return (code//243)*243+(code%3)*81+(code%243)//3

def apply_supplement(index,upper):
    if index not in (547,659):raise ValueError("unexpected real-grid supplement")
    target=tuple(row_for(index)['diagonal_weights']+[0]*6)
    records=json.loads((HERE/f"{index}.json").read_text())
    require(len(records)==(2 if index==547 else 8),"incomplete supplement")
    pairs=set()
    for a,b,rec in records:
        require(0<=a<b<729 and (a,b) not in pairs,"invalid pair label")
        pairs.add((a,b))
        wa,wb=set(word(a)),set(word(b))
        ids=tuple(tuple(c) if isinstance(c,list) else c for c in rec)
        require(1<=len(ids)<=9 and len(set(ids))==len(ids),"bad support")
        for c in ids:
            if type(c) is int and 0<=c<153:
                r,s=PAIRS[c]
                require(bool(wa & {r,s}) and bool(wb & {r,s}),"ineligible pair line")
            else:
                if type(c) is int:
                    require(153<=c<153+18*len(COEFF),"invalid plane column")
                    j=(c-153)//len(COEFF)
                else:
                    j,d,x,y=c
                    require(all(type(n) is int for n in c) and (d or x or y),"invalid plane sample")
                require(j in wa & wb,"ineligible shared plane")
        solve_positive([atom(index,c) for c in ids],target)
        if len(ids)<9:check_span(index,ids,target)
        for _ in range(5):
            upper[a]&=~(1<<b);upper[b]&=~(1<<a)
            a,b=rotated(a),rotated(b)
    return len(records)

if __name__=="__main__":
    for index in (547,659):
        print(index,apply_supplement(index,[(1<<729)-1]*729),"pair orbits verified")
