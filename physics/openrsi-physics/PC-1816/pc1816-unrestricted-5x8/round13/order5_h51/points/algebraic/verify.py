#!/usr/bin/env python3
"""Bracket each true maximum by rigorously classified positive and negative pairs."""
import argparse,gzip,json,sys
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
from seed_geometry import (S,Z,COEFF,PAIRS,all_columns,columns,conj,eligible,geometry,
    indices,inner,integer_seeds,mul,num,one,orbits,outer,plane_ray,plus,zero)
from verify_f3 import solve_positive
from f3_clique import maximum_clique as _maximum_clique
from seed_geometry import WORDS, check_seed_identities
from f3_rank import P, check_prime, span_mod

ROOT40=pow(7,(P-1)//40,P)
def require(b,msg):
    if not b:raise ValueError(msg)

def mod_atoms(seed,u):
    z5=pow(u,8,P)
    rt2=(pow(u,5,P)+pow(u,35,P))%P
    rt5=(1+2*(z5+pow(z5,-1,P)))%P
    U=integer_seeds(seed,1,2,rt2,rt5)
    axes=[tuple(int(i==j) for i in range(3)) for j in range(3)]
    rays=axes+[tuple(U[i][j]*pow(z5,i*k,P)%P for i in range(3)) for k in range(5) for j in range(3)]
    return rays

def crossmod(a,b):
    return tuple((a[i]*b[j]-a[j]*b[i])%P for i,j in ((1,2),(2,0),(0,1)))
@lru_cache(None)
def modular_columns(seed,k):
    u=pow(ROOT40,k,P);imag=pow(u,10,P)
    rays=mod_atoms(seed,u);bar=mod_atoms(seed,pow(u,-1,P))
    q=[crossmod(bar[i],bar[j]) for i,j in PAIRS]; qb=[crossmod(rays[i],rays[j]) for i,j in PAIRS]
    for j in range(18):
        i1=3*(j//3)+(j+1)%3;i2=3*(j//3)+(j+2)%3
        for d,a,b in COEFF:
            q.append(tuple((d*x+(a+b*imag)*y)%P for x,y in zip(rays[i1],rays[i2])))
            qb.append(tuple((d*x+(a-b*imag)*y)%P for x,y in zip(bar[i1],bar[i2])))
    out=[]
    for v,w in zip(q,qb):
        col=[2*x*y%P for x,y in zip(v,w)]
        for i,j in combinations(range(3),2):
            ab=v[i]*w[j];ba=v[j]*w[i]
            col.extend(((ab+ba)%P,(ba-ab)*imag%P))
        out.append(col)
    return out
@lru_cache(None)
def primal(seed,ids):
    if len(ids)<9 and any(type(j)!=int for j in ids):return False
    cols=[columns(seed)[j] if type(j)==int else outer(plane_ray(geometry(seed)[2][j[0]],*j[1:])) for j in ids]
    try:solve_positive(cols)
    except ValueError:return False
    if len(ids)==9:return True
    target=[1,1,1,0,0,0,0,0,0]
    return all(span_mod([modular_columns(seed,k)[i] for i in ids],target)
               for k in range(1,40) if gcd(k,40)==1)

def dual(seed,h,lines,planes):
    if len(h)!=9 or any(type(x)!=int for x in h) or sum(h[:3])>=0:return False
    cols=columns(seed)
    for i in lines:
        if sum((a.lo*x if x>=0 else a.hi*x) for x,a in zip(h,cols[i]))<0:return False
    H=[[Z]*3 for _ in range(3)]
    for i in range(3):H[i][i]=num(2*h[i]),zero
    for k,(i,j) in enumerate(combinations(range(3),2)):
        H[i][j]=num(h[3+2*k]),num(h[4+2*k]);H[j][i]=conj(H[i][j])
    def apply(v):
        return tuple(plus(plus(mul(row[0],v[0]),mul(row[1],v[1])),mul(row[2],v[2])) for row in H)
    for j in planes:
        u,v=geometry(seed)[2][j];hu,hv=apply(u),apply(v)
        x=inner(u,hu)[0];y=inner(v,hv)[0];a,b=inner(u,hv)
        if x.lo<0 or y.lo<0 or (x*y-a*a-b*b).lo<0:return False
    return True

def maximum_clique(graph):
    # Relabel by decreasing degree to tighten the greedy coloring bound.
    order=sorted(range(len(graph)),key=lambda i:-bin(graph[i]).count("1"))
    converted=[sum(1<<j for j,w in enumerate(order) if graph[v]>>w&1) for v in order]
    clique,nodes=_maximum_clique(converted)
    return [order[i] for i in clique],nodes

def ico_orbit_cover(a,b):
    # In column j of the scaled seed, the exceptional entry is 2, and the
    # other two are 1-sqrt(5), 1+sqrt(5). The flat sign vector with a minus
    # at the 2 is therefore perpendicular. Its five D-translates average to I/3.
    tail=WORDS[a][1:]
    return tail==WORDS[b][1:] and len(set(tail))==1

def verify(seed,strict=True):
    path=Path(__file__).with_name(f'seed-{seed}.json.gz')
    rows=json.loads(gzip.decompress(path.read_bytes()))
    pairs=orbits(seed)
    require(len(rows)==len(pairs),'pair orbit count')
    lower=[0]*729;upper=[0]*729;counts=Counter();failed=[];singles=0
    for (p,orbit),row in zip(pairs,rows):
        a,b,kind,data=row;require(p==(a,b),'pair ordering');lines,planes=eligible(a,b)
        if kind in ('p','b'):
            allowed=set(all_columns(lines,planes))
            for i in data:
                if type(i) is int:require(i in allowed,'ineligible column')
                else:require(len(i)==4 and i[0] in planes and all(type(j)==int for j in i),'ineligible custom ray')
            ids=tuple(i if type(i) is int else tuple(i) for i in data)
            require(0<len(ids)<=9 and len(set(ids))==len(ids),'unusable support')
            valid=primal(seed,ids)
            if valid and a==b:singles+=len(orbit)
        elif kind=='d':
            require(a!=b,'nonviable single word')
            valid=dual(seed,data,lines,planes)
        else:
            require(kind=='?' and data==[],'unknown tag')
            valid=seed==2 and ico_orbit_cover(a,b)
            if valid:
                kind='o'
                if a==b:singles+=len(orbit)
        if not valid:
            require(kind=='?' or not strict,'invalid '+kind+' certificate at '+str(p))
            failed.append((a,b,kind));kind='?'
        counts[kind]+=len(orbit)
        if a!=b and kind in ('d','?'):
            for i,j in orbit:
                upper[i]|=1<<j;upper[j]|=1<<i
            if kind=='d':
                for i,j in orbit:
                    lower[i]|=1<<j;lower[j]|=1<<i
    print('seed',seed,'pair counts',dict(counts),'certified singles',singles,'unresolved orbit counts',dict(Counter(r[2] for r in failed)),flush=True)
    if not strict:
        print(json.dumps({'unresolved_pair_orbits':failed}),flush=True)
    lo,ln=maximum_clique(lower);hi,hn=maximum_clique(upper)
    print(json.dumps({'seed':seed,'lower':len(lo),'upper':len(hi),'clique':lo,'nodes':[ln,hn]}),flush=True)
    if strict:require(len(lo)==len(hi)=={2:44,3:41,5:32}[seed] and singles==729,'unproved maximum or marginal viability')
    return len(lo),len(hi)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('seeds',type=int,nargs='*',default=[2,3,5]);ap.add_argument('--diagnostic',action='store_true');args=ap.parse_args()
    check_prime()
    check_seed_identities()
    require(P>6144**9 and pow(ROOT40,40,P)==1 and all(pow(ROOT40,40//q,P)!=1 for q in (2,5)), 'rank witness modulus')
    for seed in args.seeds:verify(seed,not args.diagnostic)
