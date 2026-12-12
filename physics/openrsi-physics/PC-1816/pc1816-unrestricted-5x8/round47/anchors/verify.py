#!/usr/bin/env python3
"""Exact checker for the last five-anchor orbit's real chart. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z-c*y, c*x-a*z, a*y-b*x


def bilinear(M, u, v):
    return sum(a*dot(row, v) for a, row in zip(u, M))


def form(data):
    b, c, d, e, f = data
    require(all(type(n) == int for n in data), "non-integer witness")
    W = ((-2*(b+c), f, e), (f, b, d), (e, d, c))
    require(W[0][0]+2*(b+c) == 0, "witness trace")
    adj = tuple(cross(W[i], W[j]) for i,j in ((1,2),(2,0),(0,1)))
    return W, adj, dot(W[0], adj[0])


def word(w):
    require(len(w) == 5 and set(w) <= set("012"), "invalid word")
    return tuple(3*i+int(j) for i, j in enumerate(w))


def rays(r, s, n):
    # Compact chart at r/n,s/n with nonnegative projective rescalings.
    U = [(1,1,0), (s*(n-r), -r*s, r*n), (n-r, -r, -s)]
    result = [(1,0,0), (0,1,1), (0,1,-1)]
    for _ in range(4):
        result.extend(U)
        U = [(x,-z,y) for x,y,z in U]
    return result


def strict(M, vectors):
    V = list(set(vectors))
    return all(bilinear(M, x, y) > 0 for i,x in enumerate(V) for y in V[i:])


def cover(data):
    seeds = []
    for w, coeffs in data["seeds"]:
        W, A, det = form(coeffs)
        require(det < 0, "inertia")
        seeds.append((word(w), A))
    sizes = Counter()

    def descend(x, y, n):
        if y*y > n*(x+1):
            sizes["outside"] += 1
            return
        if (20*x >= 9*(n-x) and 20*(x+1) <= 11*(n-x-1)
                and 50*y >= 41*(n-x) and 100*(y+1) <= 91*(n-x-1)):
            sizes["local"] += 1
            return
        corners = list(zip(*(rays(i,j,n) for i,j in product((x,x+1), (y,y+1)))))
        for slots, A in seeds:
            if all(strict(A, corners[k]) for k in slots):
                sizes["witness"] += 1
                return
        require(n < 8192, f"unresolved box {(x,y,n)}")
        for i,j in product((2*x,2*x+1),(2*y,2*y+1)):
            descend(i,j,2*n)

    descend(0,0,1)
    print("PASS compact square", dict(sizes), len(seeds), "one-word forms")


def local():
    F = Fraction
    require(F(41,50)>F(11,20)>F(1,2), "leaf order")
    require(1+2*F(41,50)-F(11,20)>F(11,20)*(F(31,20)/F(41,50))**2,
            "strict lower bound in the first cone")
    require(1+3*F(1,2)-6*F(11,20)**2>0, "positive factor in the second cone")
    # Degree <=3 and four distinct test points.
    for a in range(4):
        require(12*a*a*(1-a)-(1+a)==(2*a-1)*(1+3*a-6*a*a), "factorization")
    # Degree at most three per variable in the first adjugate.
    for u,v in product(range(4),repeat=2):
        W = ((-1,-u,-v),(-u,v*v,-u*v),(-v,-u*v,u*u))
        A = tuple(cross(W[i],W[j]) for i,j in ((1,2),(2,0),(0,1)))
        require(A == tuple(tuple((u*u+v*v)*x for x in row)
                           for row in ((0,u,v),(u,-1,0),(v,0,-1))), "first adjugate")
    # Multiplying by 4a^2 clears d. The residual degree is at most four.
    for a,b,c in product(range(1,6), repeat=3):
        d = F(b+c,2*a)
        W = ((4,0,0),(0,-1,-d),(0,-d,-1))
        A = tuple(cross(W[i],W[j]) for i,j in ((1,2),(2,0),(0,1)))
        require(bilinear(A,(0,1,1),(0,1,1)) == 8*(d-1), "leaf pair")
        for t in (b,c):
            require(bilinear(A,(1,a,t),(1,a,t)) == 1-d*d-4*(a*a+t*t)+8*d*a*t,
                    "second adjugate")
            require(1-d*d-4*(a*a+t*t)+8*d*a*t == 1-d*d-4*a*a+4*b*c, "common form")
    print("PASS local inequalities and cone identities")


def clique(data):
    slots = [word(w) for w in data["words"]]
    require(len(set(slots)) == len(slots) == 14, "clique size")
    pairs = list(combinations(slots,2))
    require(len(data["forms"]) == len(pairs), "incomplete pair data")
    # Enclose the point r=1/3, s=1/sqrt(3) using integers.
    n = 3*10**6
    y = 1732050
    require(3*y*y < n*n < 3*(y+1)**2, "bracket")
    cols = list(zip(rays(n//3,y,n), rays(n//3,y+1,n)))
    counts = Counter()
    for (first,second), coeffs in zip(pairs,data["forms"]):
        W,A,det = form(coeffs)
        for i,j in product(first,second):
            if i == j:
                require(det<0 and strict(A,cols[i]), "common plane")
                counts["plane"] += 1
            else:
                require(strict(W, (cross(x,y) for x,y in product(cols[i],cols[j]))),
                        "intersection of two planes")
                counts["line"] += 1
    print("PASS",len(slots),"words",len(pairs),"incompatibilities",dict(counts))


def construction():
    """Exact 14-input game over Z[sqrt(3)] in the scaled coordinates.

    Alice vectors are doubled. Bob vectors are sixfold, weights fourfold.
    """
    def mul(x,y):
        a,b=x
        c,d=y
        return a*c+3*b*d,a*d+b*c

    def add(terms):
        return tuple(map(sum,zip(*terms)))

    def neg(x):
        return -x[0],-x[1]

    def rot(u):
        x,y,z=u
        return x,neg(z),y

    def positive(w):
        a,b=w
        return (a>0 and (b>=0 or a*a>3*b*b)) or (b>0 and 3*b*b>a*a)

    O,T,D,S = (0,0),(2,0),(1,0),(0,1)
    A=[(T,O,O),(O,T,T),(O,T,neg(T))]
    basis=[(T,T,O),(T,neg(D),S),(T,neg(D),neg(S))]
    for _ in range(4):
        A.extend(basis)
        basis=list(map(rot,basis))

    def inner(u,v,metric):
        return add(mul((d,0),mul(x,y)) for d,x,y in zip(metric,u,v))

    require(all(inner(A[i+j],A[i+k],(1,2,2))==O
                for i in range(0,15,3) for j,k in combinations(range(3),2)), "Alice")
    require(all(inner(a,a,(1,2,2))!=O for a in A), "active Alice")

    J,K,H = (6,0),(12,0),(4,0)
    settings = []
    for y,z in ((J,O),((-3,0),(0,3)),((-3,0),(0,-3))):
        p=O,y,z
        settings.append([(H,(J,O,O)),((8,0),p),((8,0),rot(p))])
    u,v=(3,3),(-3,3)
    for y,z in ((u,v),(J,J),(v,u),(neg(v),u),(neg(J),J),(neg(u),v)):
        settings.append([(H,(O,y,z)),(T,(J,neg(z),y)),(T,(J,z,neg(y)))])
    settings.append([(D,(J,K,O)),(D,(J,neg(K),O)),(D,(J,O,K)),(D,(J,O,neg(K)))])
    M=[((28,-16),(J,neg(J),(12,6))),((28,-16),(J,neg(J),(-12,-6))),
       ((-60,36),(J,(0,4),O)),((8,-4),(J,neg(K),O))]
    for _ in range(4):
        settings.append(M)
        M=[(t,rot(p)) for t,p in M]
    require(len(settings)==14,"input count")
    left=set(product(*(range(i,i+3) for i in range(0,15,3))))
    masks=[]
    for M in settings:
        require(all(positive(t) and any(x!=O for x in p) for t,p in M),"positive effects")
        for i,j in product(range(3),repeat=2):
            total=add(mul(t,mul(p[i],p[j])) for t,p in M)
            expected=144*(1,2,2)[i] if i==j else 0
            require(total==(expected,0), "Bob completeness")
        Z={frozenset(i for i,a in enumerate(A) if inner(a,p,(1,1,1))==O) for t,p in M}
        masks.append(Z)
        left={w for w in left if any(z.isdisjoint(w) for z in Z)}
    require(not left,"surviving word")

    # Signed orders I, D_j, D_k, D_i. Compare the required grouped zeros.
    flips=(None,2,0,1)
    for k,t in ((0,0),(0,1),(0,2),(1,0),(2,0)):
        req={frozenset({0,1,2}-{k})}
        for g in (True,False):
            req.add(frozenset([k]+[3*i+t for i,f in enumerate(flips,1) if (f in (None,k))==g]))
        require(req in masks,"missing anchor")
    print("PASS matching 14-input construction, five anchors and all 243 words")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    cover(data)
    local()
    clique(data)
    construction()
