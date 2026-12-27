"""Independent weak radius from the exact integral of the last density."""
from functools import lru_cache
from math import factorial,comb
import gzip
import json
from run import SIZES, Q, need
from defects import locations
from section_clock import mul


@lru_cache(None)
def final_integrals(raw, group):
    values=[]
    for name in locations(str(group), SIZES[group]-1):
        l=json.loads(gzip.decompress((raw/name).read_bytes()))[0]
        # z=+1. Every odd radial mode integrates to zero.
        need(l and all(type(a) is int for row in l for a in row),"face table")
        values.append(sum(Q(row[j],1-j*j) for row in l for j in range(0,len(row),2))/(1<<104))
    need(len(values)==9,"face nodes")
    return values


def integrated_range(values, tile):
    # Global node index tile+u/(1+u), u >= 0. Include u=infinity by continuity.
    c=[Q(0)]*9
    for i,f in enumerate(values):
        poly=[f]
        for j in range(9):
            if j!=i:
                poly=mul(poly,[Q(tile-j,i-j),Q(tile+1-j,i-j)])
        c=[x+y for x,y in zip(c,poly,strict=True)]
    bern=[x/comb(8,i) for i,x in enumerate(c)]
    return min(bern),max(bern)


def terminal(raw, group, tile, row):
    l,h=integrated_range(final_integrals(raw,group),tile)
    delta=Q(row[1])
    need(0<l<=h and 0<=delta<1,"endpoint domain")
    l,h=l*(1-delta),h/(1-delta)
    tau=Q(120+4*SIZES[group],500)
    a=sum((-tau)**i/factorial(i) for i in range(30))
    b=a+tau**30/factorial(30)
    need(0<a<b and a*l<=row[16] and b*h>=row[15],"inconsistent radius bounds")
    lo,hi=max(a*l,Q(row[15])),min(b*h,Q(row[16]))
    return lo,hi,Q(row[14]),min(h,hi/a)*Q(row[12])
