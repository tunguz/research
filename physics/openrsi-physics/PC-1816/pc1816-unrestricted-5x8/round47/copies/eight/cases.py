"""Recover complete inputs from each covering search leaf."""
from itertools import product, combinations
from functools import reduce
from operator import or_
from collections import Counter


def must(condition,reason):
    if not condition:
        raise ValueError(reason)


def bits(u):
    while u:
        yield u & -u
        u &= u-1


def wt(u):
    return bin(u).count("1")


def parse(line):
    shape,colors,x,*raw = line.split()
    x = int(x)
    B = list(map(int,raw))
    adj = []
    h = 0
    for length in map(int,shape.rstrip(",").split(",")):
        n = abs(length)
        must(length < 0 or length >= 3,"component")
        for j in range(n):
            k = j+1 if length < 0 else (j+1)%n
            adj.append((1 << (h+j)) | (1 << (h+k)))
        h += n+(length<0)
    A = [[a for c,a in zip(colors,adj) if c == str(i)] for i in range(5)]
    must(all(len(g)==3 for g in A) and len(adj)==len(set(adj))==15,"Alice lists")
    must(len(B)<=8 and all(wt(g)==3 for g in B),"Bob lists")
    must(wt(x)==1 and any(x&g for g in B),"common direction")
    must(wt(reduce(or_,B)&~x)==sum(wt(g&~x) for g in B),"extra repetition")
    return A,x,B


def extra_test(A,x,B):
    """Exclude every additional Alice direction, even with more Bob inputs."""
    a = sum(A,[])
    used = reduce(or_,B)
    private = reduce(or_,(g^x for g in B if g&x))
    must(all(wt(v&private)<=1 for v in a),"private collision")
    slots = [t for t in bits(used) if sum(bool(t&v) for v in a)==1]
    clashes = 0
    def covered(u):
        return any(g&~u==0 for g in B)
    for i in range(5):
        words = [row for row in product(*(A[:i]+A[i+1:])) if not covered(reduce(or_,row))]
        tests = [(u,wt(u&~used)) for u in (reduce(or_,row) for row in words)]
        for t in range(3):
            for L in combinations(slots,t):
                y = sum(L)
                if t==2 and any(y&~v==0 for v in a):
                    continue
                if wt(y&private)>1:
                    continue
                def possible(u,f):
                    if covered(u|y):
                        return True
                    # An unused input containing x could be a true triple.
                    if (u|y)&x:
                        return f>0 and f+2-t>=2
                    return f+2-t>=3
                if not all(possible(u,f) for u,f in tests):
                    continue
                must(t==0,"nonempty extension")
                forced = set()
                for row in words:
                    if sum(wt(v&~used) for v in row)!=1:
                        continue
                    p = next(v for v in row if v&~used)
                    if not (reduce(or_,row)&x) or p&private:
                        forced.add(p)
                must(any(p&q&used for p,q in combinations(forced,2)),
                     "unresolved extension")
                clashes += 1
    return clashes


def completions(A,x,B):
    """The x-free words were covered first using complete non-x inputs."""
    words = [reduce(or_,row) for row in product(*A)]
    possible = []
    for i,b in enumerate(B):
        if not b&x and all(w&x for w in words):
            possible.append(i)
        words = [w for w in words if b&~w]
    must(not words,"uncovered words")
    for s in range(1<<len(possible)):
        out = B[:]
        for j,h in enumerate(possible):
            if (s>>j)&1:
                out[h] |= x
        yield out


def key(A,x,B):
    # Colour individualization only orders the Alice vertices. The key gives
    # the exact whole table, including any replicated occurrences.
    a = sum(A,[])
    b = list(bits(reduce(or_,B)))
    n = 20+len(b)
    colors = [0]*15+[1]*5+[2+int(z==x) for z in b]+[4]*len(B)
    adj = [[] for _ in colors]
    def link(i,j):
        adj[i].append(j)
        adj[j].append(i)
    for i,v in enumerate(a):
        link(i,15+i//3)
        for j,z in enumerate(b):
            if z&v:
                link(i,20+j)
    for i,v in enumerate(B):
        for j,z in enumerate(b):
            if z&v:
                link(n+i,20+j)

    def rec(c):
        while True:
            pairs = [(v,tuple(sorted(c[j] for j in adj[i]))) for i,v in enumerate(c)]
            ids = {v:i for i,v in enumerate(sorted(set(pairs)))}
            d = [ids[v] for v in pairs]
            if c==d:
                break
            c = d
        dist = Counter(c[:15])
        if max(dist.values()) > 1:
            pick = min((v,z) for z,v in dist.items() if v>1)[1]
            variants = []
            for i,u in enumerate(c[:15]):
                if u==pick:
                    e = c[:]
                    e[i] = max(c)+1
                    variants.append(rec(e))
            return min(variants)
        groups = sorted(tuple(sorted((c[j],a[j]) for j in range(i,i+3)))
                        for i in range(0,15,3))
        order = [v for g in groups for _,v in g]
        return tuple(sorted(tuple(sorted(sum(1<<i for i,v in enumerate(order) if v&z)
                                          for z in bits(g))) for g in B))
    return rec(colors)


def support(key):
    return dict(alice=[3]*5,bob=list(map(len,key)),
                rows=["".join("0" if v>>i&1 else "1" for g in key for v in g)
                      for i in range(15)])


def reduce_cases(lines):
    counts = Counter()
    keys = set()
    clashes = 0
    for line in lines:
        a,x,b = parse(line)
        clashes += extra_test(a,x,b)
        for out in completions(a,x,b):
            counts[sum(bool(x&g) for g in b),int(out!=b)] += 1
            keys.add(key(a,x,out))
    print("Completion counts",counts,"forced clashes",clashes,"keys",len(keys))
    return sorted(keys)
