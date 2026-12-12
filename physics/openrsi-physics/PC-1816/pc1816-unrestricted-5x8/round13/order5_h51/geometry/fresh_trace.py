"""Compatibility requirements for exhausting every clique larger than the claimed size."""
from itertools import combinations

def bits(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask-=bit

def required_pairs(adjacency,limit):
    n=len(adjacency)
    for i,row in enumerate(adjacency):
        if row>>n or row>>i&1 or any(not (adjacency[j]>>i&1) for j in bits(row)):
            raise ValueError("invalid guide graph")
    count=getattr(int,"bit_count",lambda x:bin(x).count("1"))
    order=sorted(range(n),key=lambda v:-count(adjacency[v]))
    g=[sum(1<<j for j,w in enumerate(order) if adjacency[v]>>w&1) for v in order]
    needed=set()
    nodes=0
    def put(a,b):needed.add(tuple(sorted((order[a],order[b]))))
    def prove(remain,k):
        nonlocal nodes
        nodes+=1
        if count(remain)<=k:return
        vertices=[];colors=[];masks=[];left=remain
        while left:
            av=left;group=0
            while av:
                bit=av&-av; v=bit.bit_length()-1
                group|=bit;left^=bit;av &= ~bit & ~g[v]
                vertices.append(v);colors.append(1+len(masks))
            masks.append(group)
        for v,c in zip(reversed(vertices),reversed(colors)):
            if c<=k:
                for mask in masks[:c]:
                    for a,b in combinations(bits(remain&mask),2):put(a,b)
                return
            remain^=1<<v
            near=remain&g[v]
            for a in bits(remain^near):put(a,v)
            if k<=0:raise ValueError("guide contains a larger clique")
            prove(near,k-1)
    prove((1<<n)-1,limit)
    return needed,nodes
