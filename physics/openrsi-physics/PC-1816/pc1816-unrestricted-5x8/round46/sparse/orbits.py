"""Canonical encodings for the two remaining bipartite graphs."""
from functools import lru_cache
from itertools import permutations,product
import sys


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


@lru_cache(100000)
def cycle(a,b):
    n=len(a)
    out=set()
    for j in range(n):
        for step in (-1,1):
            x="".join(a[(j+step*i)%n]+b[(j+step*i+int(step<0))%n] for i in range(n))
            out.add(x)
    return tuple(out)


@lru_cache(50000)
def tails(a,b):
    # Three paths. Exchange the two leaves independently at each centre.
    return tuple({''.join(a[i]+b[2*i+flip[i]]+b[2*i+1-flip[i]] for i in p)
                  for p in permutations(range(3)) for flip in product((0,1),repeat=3)})


def canonical(form,line):
    a,*parts=line.split()
    width=21 if form=="fork" else 18
    require(len(a)==18 and sorted(a)==list("000111222333444555"),"bad A partition")
    b=["X"]*width
    for k,s in enumerate(parts):
        t=int(s)
        require(0<t<1<<width and bin(t).count("1")==3,"bad triple")
        for i in range(width):
            if t>>i&1:
                require(b[i]=="X","reused Bob slot")
                b[i]=str(k)
    b=''.join(b)
    # Canonicalize the longest first in the long graph. Identical
    # components can be taken in either order, independently of orientation.
    if form=="long":
        components=[cycle(a[:8],b[:8]),cycle(a[8:13],b[8:13]),cycle(a[13:],b[13:])]
    else:
        components=[cycle(a[j:j+5],b[j:j+5]) for j in (0,5,10)]+[tails(a[15:],b[15:])]
    def visit(left,U,V):
        if not left:
            return ""
        first=left[0]
        options={}
        best=None
        for j in left:
            if len(components[j][0])!=len(components[first][0]):
                continue
            stride=3 if j==3 else 2
            for data in components[j]:
                x,y=U.copy(),V.copy()
                code=''.join((x.setdefault(v,str(len(x))) if i%stride==0 else
                              'X' if v=='X' else y.setdefault(v,str(len(y))))
                             for i,v in enumerate(data))
                if best is not None and code>best:
                    continue
                if best is None or code<best:
                    best=code
                    options.clear()
                options[j,tuple(x),tuple(y)]=(tuple(k for k in left if j!=k),x,y)
        return best+min(visit(*item) for item in options.values())
    return visit(tuple(range(len(components))),{},{})


def mask(form,key):
    if form=="long":
        A,B=key[::2],key[1::2]
        dims=(8,5,5)
    else:
        A=key[:30:2]+key[30::3]
        B=key[1:30:2]+''.join(x for i,x in enumerate(key[30:]) if i%3)
        dims=(5,5,5)
    require(sorted(A)==list("000111222333444555"),"bad canonical rows")
    n=len(set(B)-{"X"})
    require(n>0 and all(B.count(str(j))==3 for j in range(n)),"bad canonical columns")
    adj=[]
    for length in dims:
        s=len(adj)
        adj.extend((s+i,s+(i+1)%length) for i in range(length))
    if form=="fork":
        adj.extend((i,i+1) for i in (15,17,19))
    a=sorted(range(18),key=A.__getitem__)
    b=sorted((i for i,x in enumerate(B) if x!="X"),key=B.__getitem__)
    return dict(alice=[3]*6,bob=[3]*n,rows=[
        ''.join("0" if j in adj[i] else "1" for j in b) for i in a])


def classes(form,lines):
    return sorted({canonical(form,row) for row in lines})


if __name__=="__main__":
    kind=sys.argv[1]
    with open(sys.argv[2]) as f:
        for c in classes(kind,f):
            print(c)
