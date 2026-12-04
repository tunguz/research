#!/usr/bin/env python3
"""Independent audit of the PC-322 three-outsider exclusion.

Shares no code with verify_all.py. Differences in method:
  * candidate exterior triples are found by ONE generic brute force (no case split),
  * symmetry is not trusted: every candidate host gets the certificate transported
    by an explicit signed permutation and every transported coloring re-validated,
  * Case 3 is checked on all 12,596 anchor triples (no orbit reduction),
  * hitting-set infeasibility uses a different search (include/exclude on the most
    frequent element, with failure memo), not branch-on-first-cut.
Usage (Python 3.10+, standard library only, about a minute):
    python3.13 -EB audit/indep_check.py            # checks the folder this script lives in
    python3.13 -EB audit/indep_check.py <folder>   # checks another copy of the PC-322 folder
Reads the certificates and the starter kit; writes nothing.
"""
import json
import sys
import time
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

if sys.version_info < (3, 10):
    sys.exit("indep_check.py needs Python 3.10 or later (it uses int.bit_count); try python3.13")

ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
KIT = ROOT / "pc322-three-outsider-agent-kit"
T0 = time.time()


def say(msg):
    print(f"[{time.time() - T0:7.1f}s] {msg}", flush=True)


def check(cond, msg):
    if not cond:
        print("AUDIT FAILURE:", msg)
        sys.exit(1)


# ---------------------------------------------------------------- geometry
def norm(v):
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    check(g != 0, "zero vector")
    v = tuple(x // g for x in v)
    lead = next(x for x in v if x)
    return v if lead > 0 else tuple(-x for x in v)


def ip(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cr(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


ALPHA = sorted({norm(v) for v in product((-2, -1, 0, 1, 2), repeat=3) if v != (0, 0, 0)})
ALPHA_SET = set(ALPHA)
AIDX = {r: i for i, r in enumerate(ALPHA)}
check(len(ALPHA) == 49, "alphabet size")

_ac = {}


def anchors(x):
    r = _ac.get(x)
    if r is None:
        r = frozenset(p for p in ALPHA if ip(x, p) == 0)
        _ac[x] = r
    return r


POOL = sorted({norm(cr(a, b)) for a, b in combinations(ALPHA, 2)} - ALPHA_SET)
POOL_SET = set(POOL)
check(len(POOL) == 300, "anchored pool size")
# sanity: pool == exactly the exterior rays with >= 2 alphabet neighbours
check(all(len(anchors(x)) >= 2 for x in POOL), "pool member with <2 anchors")

SYMS = [(perm, s) for perm in permutations(range(3)) for s in product((1, -1), repeat=3)]


def lin(g, v):
    perm, s = g
    return (s[0] * v[perm[0]], s[1] * v[perm[1]], s[2] * v[perm[2]])


def act(g, v):
    return norm(lin(g, v))


for g in SYMS:
    check({act(g, p) for p in ALPHA} == ALPHA_SET, "symmetry does not preserve alphabet")
    for a, b in ((1, 2, 3), (4, -5, 6)), ((1, 0, -7), (2, 3, 5)), ((1, 1, 1), (0, 1, 2)):
        check(ip(lin(g, a), lin(g, b)) == ip(a, b), "symmetry not orthogonal")
check(len({tuple(act(g, p) for p in ALPHA) for g in SYMS}) == 24, "projective group order")
say(f"alphabet {len(ALPHA)}, anchored pool {len(POOL)}, 48 signed permutations (24 projective) checked")


def inner_pair(x):
    return any(ip(a, b) == 0 for a, b in combinations(anchors(x), 2))


# one-outsider exclusion fact
check(not any(len(anchors(x)) >= 3 and inner_pair(x) for x in POOL), "a lone anchored outsider could be critical")


def member_ok(x, y, z):
    """Necessary criticality conditions for x inside host ALPHA + {x,y,z}:
    degree >= 3 and x lies on a complete orthogonal triple."""
    ax = anchors(x)
    ny = ip(x, y) == 0
    nz = ip(x, z) == 0
    if len(ax) + ny + nz < 3:
        return False
    if inner_pair(x):
        return True
    if ny and (ax & anchors(y)):
        return True
    if nz and (ax & anchors(z)):
        return True
    return ny and nz and ip(y, z) == 0


# ------------------------------------------------ generic candidate search
# Any 3-outsider critical set with at least one anchored outsider v:
#   every other outsider is anchored (in POOL) or weak; a weak one has exactly one
#   alphabet neighbour p and is perpendicular to both other outsiders, hence equals v x p.
cands = set()
for v in POOL:
    partners = set(POOL)
    for p in ALPHA:
        partners.add(norm(cr(v, p)))
    partners -= ALPHA_SET
    partners.discard(v)
    partners = sorted(partners)
    adj = [y for y in partners if ip(v, y) == 0]
    # v alone fails (checked above), so at least one of the other two is perpendicular to v
    for y in adj:
        for z in partners:
            if z == y:
                continue
            if member_ok(v, y, z) and member_ok(y, v, z) and member_ok(z, v, y):
                cands.add(frozenset((v, y, z)))


def n_weak(E):
    return sum(1 for x in E if len(anchors(x)) <= 1)


def is_triad(E):
    return all(ip(a, b) == 0 for a, b in combinations(E, 2))


shape = {}
for E in cands:
    key = (n_weak(E), "triad" if is_triad(E) else "path")
    shape[key] = shape.get(key, 0) + 1
say(f"generic search: {len(cands)} candidate exterior triples with >=1 anchored outsider; by (weak, shape): {sorted(shape.items())}")
all_anch = {E for E in cands if n_weak(E) == 0}
mixed = {E for E in cands if n_weak(E) > 0}
check(len(all_anch) == 48, f"expected 48 all-anchored, got {len(all_anch)}")
check(len(mixed) == 228 and all(is_triad(E) for E in mixed), f"expected 228 mixed triads, got {len(mixed)}")
check(not any(k[1] == "path" and k[0] > 0 for k in shape), "a weak-centre exterior path survived")

# second, center-first route for the weak-centre path (Case 1)
path_hits = 0
weak_centres = 0
for v in POOL:
    for p in anchors(v):           # the centre's triple must be {c, v, p} with p ⟂ v
        c = norm(cr(v, p))
        if c in ALPHA_SET or anchors(c) != frozenset([p]):
            continue
        weak_centres += 1
        for w in POOL:
            if w == v or ip(w, c) != 0 or ip(w, v) == 0:
                continue
            if member_ok(w, c, v) and member_ok(v, c, w) and member_ok(c, v, w):
                path_hits += 1
check(path_hits == 0, "centre-first search found an exterior path")
say(f"centre-first Case-1 search: {weak_centres} (anchored end, weak centre) pairs, 0 complete paths")


# ---------------------------------------------------------- hitting sets
def hitting(masks, budget):
    """Exact. Returns a hitting set mask of size <= budget, or None. Also node count."""
    fam = []
    for m in sorted(set(masks), key=lambda m: (m.bit_count(), m)):
        if m == 0:
            return None, 1
        if not any(s & m == s for s in fam):
            fam.append(m)
    dead = set()
    nodes = 0

    def rec(fam, k, chosen):
        nonlocal nodes
        nodes += 1
        if not fam:
            return chosen
        key = (tuple(fam), k)
        if key in dead:
            return None
        used = 0
        lb = 0
        for m in fam:
            if m & used == 0:
                used |= m
                lb += 1
        if lb > k:
            dead.add(key)
            return None
        # most frequent element
        cnt = {}
        for m in fam:
            mm = m
            while mm:
                b = mm & -mm
                mm ^= b
                cnt[b] = cnt.get(b, 0) + 1
        e = max(cnt, key=lambda b: (cnt[b], -b))
        r = rec([m for m in fam if not m & e], k - 1, chosen | e)
        if r is not None:
            return r
        fam2 = sorted({m & ~e for m in fam}, key=lambda m: (m.bit_count(), m))
        if fam2[0] != 0:
            r = rec(fam2, k, chosen)
            if r is not None:
                return r
        dead.add(key)
        return None

    return rec(fam, budget, 0), nodes


def host_clauses(rays):
    n = len(rays)
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2) if ip(rays[i], rays[j]) == 0]
    trips = [
        (1 << i) | (1 << j) | (1 << k)
        for i, j, k in combinations(range(n), 3)
        if ip(rays[i], rays[j]) == 0 and ip(rays[i], rays[k]) == 0 and ip(rays[j], rays[k]) == 0
    ]
    return pairs, trips


def coloring_valid(pairs, trips, absent, ones):
    if ones & absent:
        return False
    for pm in pairs:
        if ones & pm == pm:
            return False
    for tm in trips:
        if tm & absent == 0 and (ones & tm).bit_count() != 1:
            return False
    return True


# --------------------------------------- predecessor: <= 2 outsiders, <= 30
pairs2 = set()
for a, b in combinations(POOL, 2):
    e = ip(a, b) == 0
    oka = len(anchors(a)) + e >= 3 and (inner_pair(a) or (e and bool(anchors(a) & anchors(b))))
    okb = len(anchors(b)) + e >= 3 and (inner_pair(b) or (e and bool(anchors(a) & anchors(b))))
    if oka and okb:
        pairs2.add(frozenset((a, b)))
soga = json.loads((KIT / "soga-pc322" / "pair-30.json").read_text())
srays = [tuple(r) for r in soga["rays"]]
check(len(srays) == 51 and set(srays[:49]) == ALPHA_SET and all(norm(r) == r for r in srays), "pair-30 host")
check({frozenset(act(g, r) for r in srays[49:]) for g in SYMS} == pairs2 and len(pairs2) == 24,
      "two-outsider candidates are not one orbit of the pair-30 host")
sp, st = host_clauses(srays)
smasks = []
for row in soga["cuts"]:
    D = sum(1 << (i - 1) for i in row["exclude"])
    O = sum(1 << (i - 1) for i in row["ones"])
    check(len(set(row["exclude"])) == len(row["exclude"]) and all(1 <= i <= 51 for i in row["exclude"] + row["ones"]), "pair-30 indices")
    check(coloring_valid(sp, st, D, O), "invalid pair-30 coloring")
    smasks.append(D)
h, nodes = hitting(smasks, 30)
check(h is None, "pair-30: a <=30 hitting set exists")
h31, _ = hitting(smasks, 31)
check(h31 is not None and all(m & h31 for m in smasks) and h31.bit_count() <= 31, "pair-30 positive control at 31")
say(f"predecessor: 24 two-outsider pairs = one orbit; {len(smasks)} colorings valid; no hitting set <=30 ({nodes} nodes); one of size {h31.bit_count()} exists at 31 (control)")

# ------------------------------- Cases 0-2: certificates, coverage, transport
cert_files = [KIT / "kochen-specker-three-outsiders" / f"host-{i}.json" for i in (1, 2)]
cert_files += [ROOT / "certificates" / f"case2-host-{i:02d}.json" for i in range(1, 11)]
certs = []
covered = {}
for f in cert_files:
    c = json.loads(f.read_text())
    host = [tuple(r) for r in c["host"]]
    check(len(host) == 52 and set(host[:49]) == ALPHA_SET and len(set(host)) == 52, f"{f.name}: host")
    E0 = host[49:]
    check(all(norm(r) == r and r not in ALPHA_SET for r in E0), f"{f.name}: exterior rays")
    for row in c["cuts"]:
        check(len(row) == 2 and all(isinstance(i, int) and not isinstance(i, bool) and 0 <= i < 52 for i in row[0] + row[1]), f"{f.name}: indices")
        check(all(i < 49 for i in row[0]), f"{f.name}: a cut omits an outsider")
    certs.append((f.name, host, c["cuts"]))
    for g in SYMS:
        E = frozenset(act(g, r) for r in E0)
        covered.setdefault(E, (len(certs) - 1, g))
check(set(covered) == cands, f"orbits of the 12 certified hosts ({len(covered)}) != candidate set ({len(cands)})")
say(f"coverage: the {len(cands)} candidates are exactly the signed-permutation images of the 12 certified hosts")

tot_col = 0
max_nodes = 0
relaxed_found = 0
min_exists = {}
for E in sorted(cands, key=lambda E: sorted(E)):
    ci, g = covered[E]
    name, host0, cuts0 = certs[ci]
    ext = sorted(E)
    rays = ALPHA + ext
    ridx = {r: i for i, r in enumerate(rays)}
    img = [ridx[act(g, r)] for r in host0]          # index map source host -> this host
    check(sorted(img) == list(range(52)), "transport is not a bijection")
    pairs, trips = host_clauses(rays)
    masks = []
    for exc, ones in cuts0:
        D = sum(1 << img[i] for i in exc)
        O = sum(1 << img[i] for i in ones)
        check(D >> 49 == 0, "transported cut omits an outsider")
        check(coloring_valid(pairs, trips, D, O), f"{name}: transported coloring invalid on host {ext}")
        masks.append(D)
        tot_col += 1
    h, nodes = hitting(masks, 27)
    check(h is None, f"{name}: hitting set of size <=27 exists for host {ext}")
    max_nodes = max(max_nodes, nodes)
    if g == SYMS[0] or ci not in min_exists:
        b = 28
        while True:
            hh, _ = hitting(masks, b)
            if hh is not None:
                check(all(m & hh for m in masks), "control hitting set does not hit")
                min_exists[ci] = b
                break
            b += 1
say(f"Cases 0-2: {len(cands)} hosts, {tot_col} transported colorings re-validated, no <=27 hitting set anywhere (max {max_nodes} nodes)")
say("  smallest alphabet budget at which the supplied cuts stop excluding, per certificate: "
    + ", ".join(f"{certs[ci][0].replace('.json','')}:{b}" for ci, b in sorted(min_exists.items())))

# --------------------------------------------------------------- Case 3
lib = json.loads((ROOT / "certificates" / "case3-alphabet-cuts.json").read_text())
lrays = [tuple(r) for r in lib["alphabet"]]
check(len(lrays) == 49 and set(lrays) == ALPHA_SET, "case3 alphabet")
lmap = [AIDX[r] for r in lrays]
ppairs, ptrips = host_clauses(ALPHA)
check((len(ppairs), len(ptrips)) == (138, 26), "alphabet pair/triple counts")
by_cut = {}
for row in lib["cuts"]:
    check(len(row) == 2 and all(isinstance(i, int) and not isinstance(i, bool) and 0 <= i < 49 for i in row[0] + row[1]), "case3 indices")
    D = sum(1 << lmap[i] for i in set(row[0]))
    O = sum(1 << lmap[i] for i in set(row[1]))
    check(coloring_valid(ppairs, ptrips, D, O), "invalid case3 coloring")
    by_cut.setdefault(D, []).append(O)
items = list(by_cut.items())
say(f"Case 3 library: {len(lib['cuts'])} colorings of P minus D valid, {len(items)} distinct D")

orth = [[ip(a, b) == 0 for b in ALPHA] for a in ALPHA]
trip_n = 0
worst = 0
min_app = 10**9
slack_hist = {}
for i, j, k in combinations(range(49), 3):
    if orth[i][j] or orth[i][k] or orth[j][k]:
        continue
    trip_n += 1
    am = (1 << i) | (1 << j) | (1 << k)
    app = [D for D, L in items if D & am == 0 and any(o & am != am for o in L)]
    min_app = min(min_app, len(app))
    h, nodes = hitting(app, 24)
    check(h is None, f"Case 3: anchors {ALPHA[i]},{ALPHA[j]},{ALPHA[k]} admit a <=24 hitting set")
    worst = max(worst, nodes)
    if trip_n % 2000 == 0:
        say(f"  ... {trip_n} anchor triples done")
check(trip_n == 12596, f"expected 12596 anchor triples, got {trip_n}")
say(f"Case 3: all {trip_n} pairwise non-orthogonal anchor triples excluded at budget 24 (>= {min_app} applicable cuts each, max {worst} nodes)")
say("INDEPENDENT AUDIT PASSED")
