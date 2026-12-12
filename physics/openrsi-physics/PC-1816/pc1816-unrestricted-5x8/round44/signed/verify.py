#!/usr/bin/env python3
"""Active six-anchor theorem. Only the Python 3.9+ standard library."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json

D = range(3)
F = (None, 2, 1, 0)
LABELS = tuple(product(D, D))
SLOTS = range(15)
ORDERS = tuple(permutations(D))


def require(value, message):
    if not value:
        raise ValueError(message)


def zeros(k, t):
    axis = frozenset(i for i in D if i != k)
    plus = frozenset([k] + [3*s+t for s, f in enumerate(F, 1) if f not in (None, k)])
    minus = frozenset([k] + [3*s+t for s, f in enumerate(F, 1) if f in (None, k)])
    return axis, plus, minus


PINS = {p: zeros(*p) for p in LABELS}


def matches(mask, active=False):
    """The active flag asserts rank-one, nonzero slots on the prescribed triples."""
    if not active or mask["alice"] != [3]*5 or not 6 <= len(mask["bob"]) <= 8:
        return False
    starts = [sum(mask["bob"][:y]) for y, n in enumerate(mask["bob"]) if n == 3]
    if len(starts) < 6:
        return False
    # Bipartite matching of distinct anchors to distinct Bob input positions.
    used = {0}
    rows = mask["rows"]
    for cols in PINS.values():
        possible = [1 << j for j, start in enumerate(starts)
                    if any(all(rows[i][start+perm[h]] == "0"
                               for h in D for i in cols[h]) for perm in ORDERS)]
        used |= {u | b for u in used for b in possible if not u & b}
        if any(bin(u).count("1") >= 6 for u in used):
            return True
    return False


def frame_supports():
    for u in product(range(1, 8), repeat=3):
        if any(x & y in (1, 2, 4) for x, y in combinations(u, 2)):
            continue
        if any(all(m >> i & 1 for m, i in zip(u, p)) for p in ORDERS):
            yield u


def fits(u, p, split, flip):
    k, t = p
    i, j = sorted(set(D)-{k})
    if not split:
        return (u[t] >> i & 1) == (u[t] >> j & 1)
    # Split branch 1 (2) forbids coordinate i (j) at the unflipped sign.
    coord = (i, j)[(split-1) ^ int(flip in (i, j))]
    return not (u[t] >> coord & 1)


def check_splits():
    frames = list(frame_supports())
    require(len(frames) == 34, "frame relaxation")
    possible = {(p, h, f): sum(1 << i for i, u in enumerate(frames) if fits(u, p, h, f))
                for p in LABELS for h in D for f in F}
    perm = sum(1 << i for i, u in enumerate(frames) if set(u) == {1,2,4})
    stats = Counter()
    for chosen in combinations(LABELS, 6):
        counts = Counter(t for k, t in chosen)
        for opts in product(D, repeat=6):
            state = [(1 << len(frames))-1]*4
            for p, h in zip(chosen, opts):
                state = [u & possible[p, h, f] for u, f in zip(state, F)]
                if not all(state):
                    break
            if not all(state):
                continue
            split = [t for (_, t), h in zip(chosen, opts) if h]
            if not split:
                stats["ordinary"] += 1
            elif len(split) == 1 and counts[split[0]] == 1:
                stats["singleton"] += 1
            else:
                require(len(split) == 6 and all(u & ~perm == 0 for u in state),
                        "unhandled split")
                stats["all axes"] += 1
    require(stats == {"ordinary": 84, "singleton": 108, "all axes": 24}, "split totals")
    print("PASS 61,236 plane assignments,", dict(stats))


def plane_list(frequent, exceptional):
    # All three-point planes are known exactly in the given stratum.
    triples = [z for cols in PINS.values() for z in cols[1:]]
    if exceptional is not None:
        last, = set(D)-set(frequent)
        for paired in [(0, F.index(exceptional)),
                       tuple(i for i, f in enumerate(F) if f not in (None, exceptional))]:
            for x, y in permutations(paired):
                triples.append(frozenset([3*(x+1)+t for t in frequent]+[3*(y+1)+last]))
    contained = [frozenset(ij) for z in triples for ij in combinations(z, 2)]
    require(len(contained) == len(set(contained)), "overlapping triples")
    return ([frozenset()] + [frozenset([i]) for i in SLOTS] + triples +
            [frozenset(ij) for ij in combinations(SLOTS, 2) if frozenset(ij) not in contained])


def bicliques(chosen, signatures):
    """Enumerate every maximal ordered pair passing the monotone tests."""
    tiles = [PINS[p] for p in chosen]
    words = [w for w in product(*(range(i, i+3) for i in range(0,15,3)))
             if all(any(z.isdisjoint(w) for z in cols) for cols in tiles)]
    forced = [pair for pair in combinations(SLOTS, 2)
              if any(sum(z.isdisjoint(pair) for z in cols) == 1 for cols in tiles)]
    hits = [sum(1 << i for i, w in enumerate(words) if not s.isdisjoint(w)) for s in signatures]
    full = (1 << len(words))-1
    neighbours = [frozenset(i for i, b in enumerate(hits) if a | b == full) for a in hits]
    universe = frozenset(range(len(hits)))
    # Every slot, and every pair forced to have nonzero G-overlap,
    # must have a simultaneous positive neighbour in each extra setting.
    tests = [frozenset(i for i, z in enumerate(signatures) if z.isdisjoint(p))
             for p in [(r,) for r in SLOTS]+forced]
    singles = frozenset(i for i,z in enumerate(signatures) if len(z) < 2)

    def ok(A):
        if len(A) < 3 and singles.isdisjoint(A):
            return False
        return all(not t.isdisjoint(A) for t in tests)

    candidates = {universe}
    for ne in neighbours:
        if ok(ne):
            candidates.update([t & ne for t in candidates if ok(t & ne)])
    for A in candidates:
        B = universe.intersection(*(neighbours[i] for i in A))
        if ok(B):
            yield ([signatures[i] for i in A], [signatures[i] for i in B])


def phase(z, k):
    """Return (label, sign) for the projected off-diagonal term."""
    if len(z) == 3 and k in z:
        i = next(i for i in z if i >= 3)
        return i % 3, -1 if F[i//3-1] in (None, k) else 1
    if len(z) == 2 and min(z) >= 3 and min(z)//3 == max(z)//3:
        i = min(z)
        return 3-sum(j % 3 for j in z), 1 if F[i//3-1] in (None, k) else -1
    return None


def cannot_cancel(A):
    for k in D:
        T = {phase(z,k) for z in A}
        if None in T or any((t,-s) in T for t,s in T):
            continue
        if all(any((t,s) not in T for t in D) for s in (-1,1)):
            return True
    return False


# 2+2+2 has scalar G, with U the Fourier basis.
# Exact arithmetic in Z[omega], omega^2+omega+1=0.
def mul(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c-b*d


def conj(z):
    a,b = z
    return a-b, -b


def dot(x,y):
    return tuple(map(sum,zip(*(mul(conj(a),b) for a,b in zip(x,y)))))


def perp(x,y):
    def minor(i,j):
        a,b = mul(x[i],y[j])
        c,d = mul(x[j],y[i])
        return conj((a-c,b-d))
    return tuple(minor((k+1)%3,(k+2)%3) for k in D)


def fourier():
    vectors = [tuple((int(i==j),0) for j in D) for i in D]
    for f in F:
        for t in D:
            vectors.append(tuple(mul((-1 if i==f else 1,0),
                                     [(1,0),(0,1),(-1,-1)][i*t%3]) for i in D))
    return vectors


def scalar_rule(A):
    require(all(len(z)>=2 for z in A), "unresolved singleton")
    if not any(all(sum(z.isdisjoint(ij) for z in sub) != 1
                   for ij in combinations(D, 2))
               for n in range(3,len(A)+1) for sub in combinations(A,n)):
        return True
    U = fourier()
    rays = []
    for z in A:
        b = perp(*(U[i] for i in sorted(z)[:2]))
        require(dot(b,b)[0] > 0 and {i for i,v in enumerate(U) if dot(v,b)==(0,0)}==z,
                "Fourier signature")
        rays.append(b)
    # Any used line whose squared overlaps with all other lines are >=1/3
    # contradicts its own trace identity. Check all possible positive subsets.
    for n in range(3,len(rays)+1):
        for sub in combinations(rays,n):
            if not any(all(3*mul(dot(x,y),dot(y,x))[0] >= dot(x,x)[0]*dot(y,y)[0]
                           for y in sub) for x in sub):
                return False
    return True


def replay():
    check_splits()
    cab = json.loads((Path(__file__).resolve().parents[2]/"round43/controls/cabello.json").read_text())
    found = set()
    for cols in PINS.values():
        idx = [j for j in range(9) if all(
            {i for i, r in enumerate(cab["rows"]) if r[3*j+h]=="0"} == z
            for h,z in enumerate(cols))]
        require(len(idx)==1, "incorrect Cabello labels")
        found.update(idx)
    require(len(found)==9, "duplicate reference anchor")
    stats = Counter()
    for chosen in combinations(LABELS,6):
        counts = Counter(t for k,t in chosen)
        profile = tuple(sorted([counts[t] for t in D],reverse=True))
        sample = dict(alice=[3]*5, bob=[4]+[3]*6+[9],
                      rows=["?"*4 + "".join("0" if i in PINS[p][j] else "?"
                              for p in reversed(chosen) for j in (2,0,1))+"?"*9 for i in SLOTS])
        require(matches(sample,active=True) and not matches(sample), "matcher failure")
        require(sum(s.count("0") for s in sample["rows"])==48, "wrong zero count")
        frequent = [t for t in D if counts[t]>=2]
        for exceptional in ([None] if len(frequent)==3 else [None,0,1,2]):
            planes = plane_list(frequent,exceptional)
            cnt = 0
            for A,B in bicliques(chosen,planes):
                cnt += 1
                if any(cannot_cancel(side) for side in (A,B)):
                    continue
                require(len(frequent)==3 and any(scalar_rule(side) for side in (A,B)),
                        "unresolved biclique")
            stats[profile,cnt] += 1
    print("PASS", sum(stats.values()), "strata, maximal ordered bicliques", dict(stats))
    require(stats=={((3,3,0),24):12, ((3,2,1),2):72, ((3,2,1),0):144,
                    ((2,2,2),12):3, ((2,2,2),4):18, ((2,2,2),8):6}, "stratum totals")
    require(not matches(cab,active=True), "must never reject nine inputs")


if __name__ == "__main__":
    replay()
