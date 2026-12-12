"""Finite part of the sparse obstruction reduction, with tiny direct chain controls."""
from itertools import combinations_with_replacement,product
from functools import lru_cache


def require(value,message):
    if not value:
        raise ValueError(message)


@lru_cache(None)
def path(n):
    # Possible homological weights in chains graded by face cardinality.
    if n==0:
        return frozenset({0})
    if n==1:
        return frozenset()
    return frozenset(r+1 for r in path(max(n-3,0)))


def cycle(n):
    return path(n-1) | frozenset(r+1 for r in path(n-3))


def direct(n,closed):
    """Compute homology over F2 directly for small components."""
    faces=[s for s in range(1<<n) if not s&(s>>1) and not
           (closed and s&1 and s>>(n-1))]
    counts=[0]*(n+2)
    ranks=[0]*(n+2)
    pivots={}
    for index,s in enumerate(faces):
        weight=bin(s).count("1")
        counts[weight]+=1
        border=0
        for i in range(n):
            if s>>i&1:
                border ^= 1<<pivots[s^(1<<i)][0]
        # Chain indices and elimination pivots have separate keys.
        pivots[s]=(index,None)
        while border:
            j=border.bit_length()-1
            if ("boundary",j) not in pivots:
                pivots["boundary",j]=border
                ranks[weight]+=1
                break
            border^=pivots["boundary",j]
    return {j:counts[j]-ranks[j]-ranks[j+1] for j in range(n+1)
            if counts[j]>ranks[j]+ranks[j+1]}


def classify():
    for n in range(17):
        require(set(direct(n,False))==path(n),"path homology control")
        if n>=4 and n%2==0:
            require(set(direct(n,True))==cycle(n),"cycle homology control")
    # Each exceptional cycle consumes at least five slots on the smaller
    # side. The proof forces every obstructing input to be ternary.
    components=[]
    for n in range(1,46):
        for r in path(n):
            require(3*r>=n,"bad path cost")
            if n<=9 and 3*r==n:
                for i in {n//2,(n+1)//2}:
                    components.append((i,n-i,"P"+str(n)))
        if n>=6 and n%2==0:
            for r in cycle(n):
                require(3*r>=n-1 and (3*r>=n or n%3==1),"bad cycle cost")
                if n<=9 and 3*r==n:
                    components.append((n//2,n//2,"C"+str(n)))
    bad=[n for n in range(6,46,2) if any(3*r==n-1 for r in cycle(n))]
    require(bad==[10,16,22,28,34,40],"unexpected exceptional cycle")
    labels=set()
    for m,n in [(6,7)]:  # at most seven whole inputs can occur on the other side
        for x,y in product(range(1,m+1),range(1,n+1)):
            for lengths in combinations_with_replacement(bad,3):
                h=sum(lengths)//2
                if h>min(3*x,3*y):
                    continue
                for k in range(4):
                    for L in combinations_with_replacement(components,k):
                        if h+sum(a for a,b,t in L)==3*x and h+sum(b for a,b,t in L)==3*y:
                            labels.add((x,y,lengths,tuple(sorted(t for a,b,t in L))))
    c=(10,10,10)
    require(labels=={(5,5,c,()),(6,6,c,("C6",)),(6,6,c,("P6",)),
                     (6,6,c,("P3","P3")),(6,6,(10,10,16),()),
                     (6,7,c,("P3","P3","P3"))},"unexpected skeleton")
    print("PASS direct F2 controls through 16 vertices and six possible sparse skeletons")


if __name__=="__main__":
    classify()
