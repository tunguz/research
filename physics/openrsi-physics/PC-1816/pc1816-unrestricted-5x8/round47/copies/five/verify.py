#!/usr/bin/env python3
"""Rebuild the five-input cases and check integer loss certificates."""
import gzip
import json
import os
import subprocess
import sys
from collections import Counter
from functools import reduce
from itertools import product, combinations
from operator import or_
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CYCLES = HERE.parents[2] / "round46" / "repeated"
sys.path.insert(0, str(CYCLES))
import cycles_verify as cy
import loss


def must(ok, msg):
    if not ok:
        raise ValueError(msg)


def weight(v):
    return bin(v).count("1")


def bits(u):
    while u:
        yield u & -u
        u &= u-1


def parse(line, r):
    components, colors, *raw = line.split()
    groups = list(map(int, raw))
    must(1 <= len(groups) <= 8 and all(weight(g) >= 3 for g in groups), "Bob counts")
    must(sum(map(weight, groups)) == weight(reduce(or_, groups)), "Bob reuse")
    must(colors.count("x") == 1 and len(colors) == 16-r, "copy mark")
    adj = []
    h = 0
    for length in map(int, components[:-1].split(",")):
        n = abs(length)
        must(length < 0 or n >= 3, "component")
        for j in range(n):
            k = j+1 if length < 0 else (j+1) % n
            adj.append((1 << (h+j)) | (1 << (h+k)))
        h += n + (length < 0)
    must(len(colors) == len(set(adj)) == len(adj), "Alice positions")
    must(max(groups) < 1 << h, "Bob positions")
    families = [[z for c, z in zip(colors, adj) if c == str(i)] for i in range(5)]
    common = adj[colors.index("x")]
    private = families[:r]
    other = families[r:]
    must(list(map(len, families)) == [2]*r+[3]*(5-r), "Alice counts")
    must(weight(reduce(or_, sum(private, []))) == 4*r, "private collision")
    for W in product(*([g+[common] for g in private]+other)):
        blocked = reduce(or_, W)
        must(any(b & ~blocked == 0 for b in groups), "uncovered word")
    return common, private, other, groups


def fails_matching(private, groups):
    """One private ray cannot be G-orthogonal to two other private rays."""
    P = sum(private, [])
    return any(sum(any(b & ~(a|z) == 0 for b in groups)
                   for z in P if a != z) >= 2 for a in P)


def key(x, P, R, B):
    """Order Alice directions by individualizing tied colour classes.

    A key gives all incidences as explicit bit masks. Even a nonminimal
    ordering would be valid. Canonicalization reduces duplicate work.
    """
    a = [x]+sum(P, [])+sum(R, [])
    nA = len(a)
    nI = nA+5
    b = [z for u in B for z in bits(u)]
    idx = {z:i for i,z in enumerate(a)}
    colors = [0]+[1]*2*len(P)+[2]*3*len(R)+[3]*len(P)+[4]*len(R)+[5]*len(b)+[6]*len(B)
    adj = [[] for _ in colors]

    def link(i,j):
        adj[i].append(j)
        adj[j].append(i)

    for i,g in enumerate(P+R):
        for a0 in g:
            link(idx[a0], nA+i)
    for i,w in enumerate(a):
        for j,z in enumerate(b):
            if w & z:
                link(i,nI+j)
    for i,g in enumerate(B):
        for j,z in enumerate(b):
            if g & z:
                link(nI+j,nI+len(b)+i)

    def rec(c):
        while True:
            pairs = [(v,tuple(sorted(c[j] for j in adj[i]))) for i,v in enumerate(c)]
            ids = {x:i for i,x in enumerate(sorted(set(pairs)))}
            d = [ids[x] for x in pairs]
            if c == d:
                break
            c = d
        dist = Counter(c[:nA])
        if max(dist.values()) > 1:
            pick = min((n,j) for j,n in dist.items() if n>1)[1]
            variants = []
            for i,u in enumerate(c[:nA]):
                if u == pick:
                    e = c[:]
                    e[i] = max(c)+1
                    variants.append(rec(e))
            return min(variants)

        rows = [x]
        for family in (P,R):
            ordered = sorted(tuple(sorted((c[idx[q]],q) for q in O)) for O in family)
            rows.extend(q for g in ordered for _,q in g)
        vals = [tuple(sorted(sum(1 << i for i,v in enumerate(rows) if v & z)
                             for z in bits(g))) for g in B]
        return len(P), tuple(sorted(vals))

    return rec(colors)


def lists(r):
    return [[0,2*j+1,2*j+2] for j in range(r)] + [
        list(range(j,j+3)) for j in range(1+2*r,16-r,3)]


def support(k, extra=None):
    r,B = k
    A = lists(r)
    if extra is not None:
        A[extra].insert(0,0)
    return dict(alice=list(map(len,A)), bob=list(map(len,B)),
                rows=["".join("0" if v >> i & 1 else "1" for g in B for v in g)
                      for i in sum(A,[])])


def extensions(k):
    """Test one possible extra Alice answer against all other retained lists."""
    r,B = k
    A = lists(r)
    a = sum(B, ())
    must(all(len(g) == 3 for g in B), "nonternary remainder")
    masks = [7 << j for j in range(0,len(a),3)]
    hit = [sum(1 << j for j,z in enumerate(a) if z >> i & 1) for i in range(16-r)]
    free = [2-weight(v) for v in hit]
    must(min(free) >= 0 and all(1 <= weight(z) <= 2 for z in a), "degree")
    slots = [j for j,z in enumerate(a) if weight(z)==1]

    def covered(u):
        return any(g & ~u == 0 for g in masks)

    copies = []
    clashes = 0
    for i in range(r,5):
        words = [set(W) for W in product(*(A[:i]+A[i+1:]))]
        # If the extra direction is x, count its free incidences only once.
        old = [W|{0} for W in words if not covered(reduce(or_,(hit[j] for j in W|{0})))]
        if all(sum(free[j] for j in W) >= 3 for W in old):
            must(not old, "copy would need further Bob inputs")
            copies.append(i)
        tests = [(reduce(or_,(hit[j] for j in W)), [j for j in W for _ in range(free[j])])
                 for W in words]
        for t in range(3):
            for chosen in combinations(slots,t):
                if t==2 and a[chosen[0]] & a[chosen[1]]:
                    continue  # New direction would make an all-zero rectangle.
                c = sum(1 << z for z in chosen)
                # A new Bob input needs at least three distinct neighbour incidences.
                if any(len(F)+2-t < 3 and not covered(u|c) for u,F in tests):
                    continue
                must(t==0, "distinct extra direction survives")
                forced = {F[0] for u,F in tests if len(F)==1 and not covered(u)}
                must(any(hit[p] & hit[q] for p,q in combinations(forced,2)),
                     "cannot force a repeated common perpendicular")
                clashes += 1
    must(len(copies) <= 1, "multiple extra occurrences")
    return copies, clashes


def enlarged(line):
    a,z = cy.adapted(line,0)
    A = [sum(1 << j for j in range(15) if 15*i+j in z) for i in range(15)]
    masks = [7 << i for i in range(0,15,3)]
    for i,x in enumerate(A):
        for t in range(1,5):
            for S in combinations([j for j in range(5) if j != i//3],t):
                L = [A[3*j:3*j+3]+([x] if j in S else []) for j in range(5)]
                if all(any(q & ~reduce(or_,W) == 0 for q in masks) for W in product(*L)):
                    rows = sum(([j,j+1,j+2]+([i] if j//3 in S else []) for j in range(0,15,3)),[])
                    yield dict(alice=[3+(j in S) for j in range(5)], bob=a,
                               rows=["".join("0" if j*15+l in z else "1" for l in range(15))
                                     for j in rows])


def jobs():
    with TemporaryDirectory() as tmp:
        def build(file):
            binary = Path(tmp)/file.stem
            subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",file,
                            "-o",binary], check=True)
            return binary

        reps = cy.search(build(CYCLES/"cycles.cpp"),5,1)
        records = json.loads(gzip.decompress((CYCLES/"cycles.json.gz").read_bytes()))
        cy.check(reps,records,5)
        extended = [m for line in sorted(reps) for m in enlarged(line)]
        must(len(extended) == 32, "three-cycle extension count")
        yield from extended

        exe = build(HERE/"whole.cpp")
        keys = set()
        for r,expected in ((2,(1026,716)), (3,(448,448))):
            run = subprocess.run([exe,str(r)], text=True, capture_output=True, check=True)
            lines = run.stdout.splitlines()
            excluded = 0
            for line in lines:
                x,P,R,B = parse(line,r)
                if fails_matching(P,B):
                    excluded += 1
                else:
                    keys.add(key(x,P,R,B))
            must((len(lines),excluded) == expected, "leaf counts")
            print("PASS",run.stderr.strip(),excluded,"private matching exclusions")
        must(len(keys)==95, "key count")
        expansions = clashes = 0
        for k in sorted(keys):
            yield support(k)
            copies,count = extensions(k)
            clashes += count
            for i in copies:
                yield support(k,i)
                expansions += 1
        must((expansions,clashes) == (33,3), "extra directions")
        print("PASS 95 base cases, 33 possible copies and 3 forced common perpendicular clashes")


def replay():
    data = json.loads(gzip.decompress((HERE/"loss.json.gz").read_bytes()))
    counts = Counter()
    values = []
    for i,m in enumerate(jobs()):
        kind,record = data[i]
        method = {"joint":loss.verify, "conditional":loss.verify_conditional}[kind]
        values.append(method(m["alice"],m["bob"],loss.forbidden(m),record))
        counts[kind] += 1
    must(len(values)==len(data)==160, "archive size")
    print("PASS",dict(counts),"positive-loss certificates, minimum",min(values))


if __name__=="__main__":
    replay()
