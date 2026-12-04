"""Numeric (60-digit) cross-check of the non-load-bearing Case-3 census in PROOF.md:
205 realizable anchor orbits, 7,832 fixed-frame all-weak triads, 335 triad orbits."""
from decimal import Decimal as D, getcontext
from itertools import combinations, permutations, product
from math import gcd
getcontext().prec = 60
EPS = D(10) ** -40

def norm(v):
    g = 0
    for x in v: g = gcd(g, abs(x))
    v = tuple(x // g for x in v)
    lead = next(x for x in v if x)
    return v if lead > 0 else tuple(-x for x in v)
def ip(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def cr(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
ALPHA = sorted({norm(v) for v in product((-2,-1,0,1,2), repeat=3) if any(v)})
SYMS = [(perm, s) for perm in permutations(range(3)) for s in product((1,-1), repeat=3)]

def unit(x):
    n = (x[0]*x[0] + x[1]*x[1] + x[2]*x[2]).sqrt()
    x = tuple(c / n for c in x)
    lead = next(c for c in x if abs(c) > EPS)
    return x if lead > 0 else tuple(-c for c in x)
def key(x): return tuple(int((c * D(10)**25).to_integral_value()) for c in x)
def nbrs(x): return [a for a in ALPHA if abs(ip(x, a)) < EPS]
def in_alpha(x):
    return any(all(abs(c) < EPS for c in cr(x, a)) for a in ALPHA)

def triads_for(p, q, r):
    others = [a for a in ALPHA if ip(a, p) == 0]
    b1 = others[0]; b2 = cr(p, b1)                       # integer basis of p-perp
    qr = ip(q, r)
    q1, q2, r1, r2 = ip(q, b1), ip(q, b2), ip(r, b1), ip(r, b2)
    A = qr*ip(b1, b1) - q1*r1
    B = 2*qr*ip(b1, b2) - (q1*r2 + q2*r1)
    C = qr*ip(b2, b2) - q2*r2
    assert (A, B, C) != (0, 0, 0)
    roots = []
    if A == 0:
        roots.append((D(1), D(0)))
        if B != 0: roots.append((D(-C), D(B)))
    else:
        disc = B*B - 4*A*C
        if disc == 0: roots.append((D(-B), D(2*A)))
        elif disc > 0:
            sq = D(disc).sqrt()
            roots += [(D(-B) + sq, D(2*A)), (D(-B) - sq, D(2*A))]
    out = []
    for s, h in roots:
        u = unit(tuple(s*b1[i] + h*b2[i] for i in range(3)))
        v = unit(cr(u, tuple(D(c) for c in q)))
        w = unit(cr(u, v))
        assert abs(ip(w, r)) < EPS and abs(ip(u, p)) < EPS and abs(ip(v, q)) < EPS
        if in_alpha(u) or in_alpha(v) or in_alpha(w): continue
        if nbrs(u) == [p] and nbrs(v) == [q] and nbrs(w) == [r]:
            out.append((u, v, w))
    return out

real_triples, triads = set(), {}
n = 0
for p, q, r in combinations(ALPHA, 3):
    if ip(p, q) == 0 or ip(p, r) == 0 or ip(q, r) == 0: continue
    n += 1
    sols = triads_for(p, q, r)
    if sols: real_triples.add(frozenset((p, q, r)))
    for t in sols:
        triads[frozenset(key(x) for x in t)] = t
def act(g, v):
    perm, s = g
    return norm((s[0]*v[perm[0]], s[1]*v[perm[1]], s[2]*v[perm[2]]))
orbits = {min(tuple(sorted(act(g, a) for a in t)) for g in SYMS) for t in real_triples}
def actD(g, x):
    perm, s = g
    return unit(tuple(s[i]*x[perm[i]] for i in range(3)))
torb = {min(tuple(sorted(key(actD(g, x)) for x in t)) for g in SYMS) for t in triads.values()}
print(f"anchor triples scanned: {n}")
print(f"realizable anchor triples: {len(real_triples)} in {len(orbits)} orbits   (PROOF.md: 205 orbits)")
print(f"distinct all-weak triads: {len(triads)}   (PROOF.md: 7,832)")
print(f"triad orbits: {len(torb)}   (PROOF.md: 335)")
# prompt's two algebraic tests
t1 = triads_for((1,0,0), (1,-1,0), (1,2,1)); t2 = triads_for((1,0,0), (1,1,1), (1,-1,1))
print("test 1 genuine triads:", len(t1), " u2/u1 ratios:", [str(t[0][2]/t[0][1])[:12] for t in t1], "| test 2 genuine triads:", len(t2))
