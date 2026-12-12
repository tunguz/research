#!/usr/bin/env python3
"""Finite checks for five retained inputs. Python 3.9+, standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

D, F, SLOTS = range(3), (None, 2, 1, 0), range(15)
ORDERS = tuple(permutations(D))
DISTINCT = ((0, 0), (1, 0), (2, 0), (0, 1), (1, 2))


def require(condition, why):
    if not condition:
        raise ValueError(why)


def zeros(k, t):
    axis = frozenset(i for i in D if i != k)
    plus = frozenset([k] + [3*s+t for s, f in enumerate(F, 1) if f not in (None, k)])
    minus = frozenset([k] + [3*s+t for s, f in enumerate(F, 1) if f in (None, k)])
    return axis, plus, minus


PINS = {p: zeros(*p) for p in product(D, D)}


def representatives():
    groups = Counter()
    for c in combinations(PINS, 5):
        counts = Counter(t for k, t in c)
        single = [k for k, t in c if counts[t] == 1]
        if len(single) == 1:
            groups[min(tuple(sorted((pi[k], pj[t]) for k, t in c))
                       for pi in ORDERS for pj in ORDERS)] += 1
        elif len(single) == 2 and single[0] != single[1]:
            require(any(set(c) == {(pi[k], pj[t]) for k, t in DISTINCT}
                        for pi in ORDERS for pj in ORDERS), "distinct orbit")
            groups[DISTINCT] += 1
    require(sorted(groups.values()) == [9, 18, 18, 18, 36], "orbit sizes")
    return groups


def split_check(group):
    frames = [u for u in product(range(1, 8), repeat=3)
              if not any(a & b in (1, 2, 4) for a, b in combinations(u, 2))
              and any(all(m >> i & 1 for m, i in zip(u, perm)) for perm in ORDERS)]
    require(len(frames) == 34, "support relaxation")

    def fits(u, p, branch, f):
        k, t = p
        i, j = sorted(set(D)-{k})
        if branch == 0:  # unsplit
            return (u[t] >> i & 1) == (u[t] >> j & 1)
        if branch < 3:  # order of the two coordinate lines
            omitted = (i, j)[(branch-1) ^ int(f in (i, j))]
            return not (u[t] >> omitted & 1)
        # One rank-two block forces both designated slots onto axis k.
        # Leave the other two slots unrestricted here.
        return int(f in (i, j)) != branch-3 or u[t] == 1 << k

    count = Counter(t for k, t in group)
    checks = [range(3 if count[t] > 1 else 5) for k, t in group]
    stats = Counter()
    for branches in product(*checks):
        choices = [[u for u in frames if all(fits(u, p, b, f)
                                            for p, b in zip(group, branches))] for f in F]
        if not all(choices):
            continue
        if any(all(1 << i in u for us in choices for u in us) for i in D):
            stats["axis"] += 1
        else:
            require(all(b == 0 or (count[t] == 1 and b in (1, 2))
                        for (_, t), b in zip(group, branches)), "unresolved split")
            stats["singleton" if any(branches) else "unsplit"] += 1
    require(stats["unsplit"] == 1, "unsigned control")
    return stats


def real_boundary():
    """Negative-trace witnesses. Entries of W in cyclic order starting at i
    are ((x,d,e),(d,a,c),(e,c,b)). Test the quadratic of adj(W).
    """
    seeds = [(0, 1, 1, 0, 0, -k) for k in range(2, 15)]
    seeds += [(0, 1, 1, 0, 1, -2), (0, 1, 1, 0, 2, -4),
              (0, 1, 2, 1, 3, -7), (0, 1, 2, 1, 3, -6),
              (0, 2, 1, 0, 3, -5), (0, 2, 1, 1, 3, -6),
              (0, 2, 1, 1, 4, -8), (0, 3, 1, 1, 4, -6),
              (0, 4, 1, 1, 6, -10), (0, 5, 1, 2, 7, -12),
              (2, 1, 2, 1, 3, -2), (2, 1, 2, 1, 4, -2)]

    def rays(j, y, z):
        return ((1, y, -z), (2*j-128, 2*j*y, 2*j*z),
                (384-4*j, y*(128-4*j), z*(384-4*j)))

    def works(seed, j):
        i, a, b, c, d, e = seed
        x = -1-a-b
        require(a > 0 and a*b > c*c, "axis restriction")

        def form(v):
            r, s, t = v[i:] + v[:i]
            return ((a*b-c*c)*r*r + (b*x-e*e)*s*s + (a*x-d*d)*t*t
                    + 2*((d*e-x*c)*s*t + (c*d-a*e)*r*t + (c*e-b*d)*r*s))

        def good(u, v):
            return (form(u) >= 0 and form(v) >= 0
                    and form(tuple(s+t for s, t in zip(u, v))) >= form(u)+form(v))

        return all(any(good(u, v) for u, v in zip(rays(j, y, z), rays(j+1, y, z)))
                   for y, z in product((1, -1), repeat=2))

    for j in range(48):
        require(any(works(seed, j) for seed in seeds), f"missing interval {j}")
    print("PASS 48 closed intervals on the real boundary")


def signatures(exceptional):
    triples = [z for cols in PINS.values() for z in cols[1:]]
    return complete_planes(triples, exceptional)


def complete_planes(triples, exceptional):
    for h, t in exceptional:
        for x in range(4):
            y, = [y for y in range(4) if y != x and
                  (F[y] in (None, h)) == (F[x] in (None, h))]
            triples.append(frozenset(3*(1+(y if q == t else x))+q for q in D))
    contained = [frozenset(ij) for z in triples for ij in combinations(z, 2)]
    require(len(contained) == len(set(contained)), "overlapping triples")
    return ([frozenset()] + [frozenset([i]) for i in SLOTS] + triples +
            [frozenset(ij) for ij in combinations(SLOTS, 2) if frozenset(ij) not in contained])


def strata(group):
    if group != DISTINCT:
        counts = Counter(t for k, t in group)
        lone, = [p for p in group if counts[p[1]] == 1]
        return [(), (lone,)]
    # Entry classes of the squared-modulus matrix. Retain every partial
    # matching of the three rows with the three columns, even if infeasible.
    classes = ("xqd", "ydr", "zxy")
    symbols = sorted(set("".join(classes)))
    choices = []
    for flags in product((0, 1), repeat=len(symbols)):
        chosen = {s for s, flag in zip(symbols, flags) if flag}
        E = tuple((i, t) for i, t in product(D, D) if classes[i][t] in chosen)
        if len({i for i, _ in E}) == len(E) == len({t for _, t in E}):
            choices.append(E)
    return choices


def sign(slot, k):
    """Relative sign on the pair complementary to k."""
    return 1 if F[slot//3-1] in (None, k) else -1


def coefficient(z, k, vertex):
    """Real coefficients of the projected term in (H0,H1,H2), up to scale.
    Here vertex is a vertex of the row-probability simplex. None leaves the direction unrestricted.
    """
    if len(z) < 2:
        return None
    v = [0, 0, 0]
    if not z.isdisjoint(set(D)-{k}):
        return v
    if k in z:
        a = min(z-{k})
        v[a % 3] = -sign(a, k)
        return v
    if len(z) == 3:
        z = [i for i in z if sum(t//3 == i//3 for t in z) == 2]  # exceptional pair in a single basis
    a, b = sorted(z)
    t, u = a % 3, b % 3
    if a//3 == b//3:
        v[3-t-u] = sign(a, k)
    else:
        require(t != u, "one label in two signed settings")
        c = [-1 if i == vertex else 1 for i in D]
        # Relative signs come from the OTHER incident Alice column.
        v[t] = sign(b, k)*c[u]
        v[u] = sign(a, k)*c[t]
    return v


def transverse_cuts(planes):
    for k in D:
        endpoints = [[coefficient(z, k, p) for p in D] for z in planes]
        for a, b in permutations(D, 2):
            up = down = 0
            for i, line in enumerate(endpoints):
                if any(v is None or v[a] > v[b] for v in line):
                    up |= 1 << i
                if any(v is None or v[a] < v[b] for v in line):
                    down |= 1 << i
            yield up, down


def bitcount(n):
    return bin(n).count("1")


def cluster(slot):
    """Return family A/B, sign and label in the common-omission chart."""
    x = slot//3
    return (0 if x in (1, 4) else 1), (1 if x in (1, 2) else -1), slot % 3


def chartplanes(group, exceptional, mixed):
    triples = [z for p in group for z in PINS[p][1:]]
    if mixed:
        loc = {cluster(i): i for i in range(3, 15)}
        for eps, r in product((-1, 1), repeat=2):
            q = 1 if eps*mixed > 0 else 2
            triples.append(frozenset((1 if eps == 1 else 2,
                                      loc[0, eps*r, 3-q], loc[1, r, q])))
    return complete_planes(triples, exceptional)


def chart_info(z):
    """Flags for two leaf coordinates, then six cancellation signs.
    Entries in the latter are representatives of signs only. None is free.
    """
    if len(z) < 2:
        return (True, True), (None,)*6
    if z == {1, 2}:
        return (False, False), (0,)*6
    if 0 in z:
        if len(z) == 2:
            return (True, True), (0, 0, 0, 0, 1 if 1 in z else -1, None)
        family, _, t = cluster(max(z))
        return (t != 0 or family == 1, t != 0 or family == 0), (
            0, 0, 0, 0, 0, (1-2*family)*(0, 1, -1)[t])

    if len(z) == 3:
        if min(z) >= 3:
            z = [i for i in z if sum(i//3 == j//3 for j in z) == 2]
        else:
            z = [i for i in z if i >= 3]
    if min(z) < 3:
        eps = 1 if min(z) == 1 else -1
        family, s, t = cluster(max(z))
        u, v = s*(1, -1, -1)[t], s*(0, 1, -1)[t]
        if family == 0:
            return (True, True), (-u if not v else None, -eps*v, -v, eps*u, eps, None)
        return (True, True), (eps*u, v, eps*v, -u if not v else None, eps, None)

    (a, s, t), (b, r, q) = sorted(map(cluster, z))
    u, v = s*(1, -1, -1)[t], s*(0, 1, -1)[t]
    w, h = r*(1, -1, -1)[q], r*(0, 1, -1)[q]
    if a != b:
        d = s*r*(1 if q == t else -1)
        return (True, True), (-w*d, v*d, -h*d, -u*d, -d, None)
    require(t != q, "missing axis in antipodal pair")
    d = s*r*(1 if (q-t) % 3 == 1 else -1)
    x, y = d*(v-h), d*(w-u)
    live, real = (True, True), None
    if s == r:
        third = 3-t-q
        live = (third != 0 or a == 0, third != 0 or a == 1)
        real = (1-2*a)*(0, -1, 1)[third]
    elif t != 0 and q != 0:
        x = None
    else:
        y = None
    if a == 0:
        return live, (x, 0, y, 0, 0, real)
    return live, (0, -y if y is not None else None, 0, x, 0, real)


def chart_tests(planes, tests):
    records = [chart_info(z) for z in planes]
    for j in range(2):
        tests.append(sum(1 << i for i, (live, _) in enumerate(records) if live[j]))
    for j in range(6):
        values = [record[j] for _, record in records]
        for s in (-1, 1):
            yield (sum(1 << i for i, v in enumerate(values) if v is None or s*v > 0),
                   sum(1 << i for i, v in enumerate(values) if v is None or s*v < 0))


def gaussian_controls(group):
    """Direct checks of all chart flags at one generic and one mixed point."""
    def mul(z, w):
        a, b = z
        c, d = w
        return a*c-b*d, a*d+b*c

    def conj(z):
        return z[0], -z[1]

    def minor(x, y, i, j):
        a, b = mul(x[i], y[j])
        c, d = mul(x[j], y[i])
        return a-c, d-b

    def dot(x, y):
        return tuple(map(sum, zip(*(mul(a, conj(b)) for a, b in zip(x, y)))))

    # xi=(3+4i)/5. Rows below give integer multiples of (1,L_t).
    for mixed, lifts in [(0, ((3, 2, 0), (2, -3, 2), (4, -6, -13))),
                         (1, ((3, 4, 0), (4, -3, 5), (4, -3, -5)))]:
        zero, xi = (0, 0), (3, 4)
        rays = [((1, 0), zero, zero), (zero, (5, 0), xi), (zero, (5, 0), (-3, -4))]
        for i in range(3, 15):
            family, s, t = cluster(i)
            a, u, v = lifts[t]
            if family:
                rays.append(((5*a, 0), mul(xi, (-s*v, 0)), mul(xi, (s*u, 0))))
            else:
                rays.append(((a, 0), (s*u, 0), (s*v, 0)))
        for i in range(0, 15, 3):
            require(all(dot(x, y) == zero for x, y in combinations(rays[i:i+3], 2)),
                    "chart orthogonality")
        for z in chartplanes(group, (), mixed):
            if len(z) < 2:
                continue
            x, y = (rays[i] for i in sorted(z)[:2])
            b = [minor(x, y, (k+1) % 3, (k+2) % 3) for k in D]
            require({i for i, v in enumerate(rays) if dot(v, b) == zero} == z,
                    "chart incidence")
            live, record = chart_info(z)
            require(all(on or val == zero for on, val in zip(live, b[1:])), "leaf flag")
            values = []
            for w in b[1:]:
                re, im = mul(w, conj(b[0]))
                values.extend((4*re-3*im, im))
            values.extend(reversed(mul(b[1], conj(b[2]))))
            require(all(t is None or (t == v == 0 or t*v > 0)
                        for t, v in zip(record, values)), "chart orientation")
    print("PASS Gaussian-integer directions at generic and mixed points")



def three_inputs(group, exceptional, chart=None):
    tiles = [PINS[p] for p in group]
    words = [w for w in product(*(range(i, i+3) for i in range(0, 15, 3)))
             if all(any(z.isdisjoint(w) for z in cols) for cols in tiles)]

    planes = (signatures(exceptional) if chart is None
              else chartplanes(group, exceptional, chart))
    hits = [sum(1 << i for i, w in enumerate(words) if not s.isdisjoint(w)) for s in planes]
    full = (1 << len(words))-1
    universe = (1 << len(planes))-1
    free = sum(1 << i for i, z in enumerate(planes) if len(z) < 2)
    forced = [ij for ij in combinations(SLOTS, 2)
              if any(sum(z.isdisjoint(ij) for z in cols) == 1 for cols in tiles)]
    forced += [(i, j) for i, j in combinations(SLOTS, 2)
               if (3 <= i and i % 3 != j % 3 and i//3 != j//3) or i < 3 <= j]
    if chart is not None:
        forced += [(i, j) for i, j in combinations(range(3, 15), 2)
                   if i % 3 == j % 3 == 0 or cluster(i)[0] != cluster(j)[0]]
    tests = [sum(1 << i for i, z in enumerate(planes) if z.isdisjoint(pair))
             for pair in [(a,) for a in SLOTS]+forced]
    cuts = list(transverse_cuts(planes) if chart is None else chart_tests(planes, tests))

    @lru_cache(maxsize=None)
    def viable(side):
        while True:
            if not side & free and bitcount(side) < 3:
                return False
            if not all(side & t for t in tests):
                return False
            before = side
            for up, down in cuts:
                if not side & up:
                    side &= ~down
            if side == before:
                return True

    def eligible(targets):
        return sum(1 << i for i, h in enumerate(hits) if h & targets == targets)

    if not exceptional and chart is None:
        # The four omitted genuine Cabello measurements pass every local
        # test and do cover all words left by the five anchors.
        left = full
        for p in set(PINS)-set(group):
            side = sum(1 << planes.index(z) for z in PINS[p])
            require(viable(side), "Cabello measurement rejected")
            kill = full
            for z in PINS[p]:
                kill &= hits[planes.index(z)]
            left &= ~kill
        require(left == 0, "Cabello positive control")
    # Some measurement excludes at least one third of the surviving words.
    targets = {full}
    for h in hits:
        targets.update([a & h for a in targets if bitcount(a & h) >= (len(words)+2)//3])
    maximal = []
    for a in sorted(targets, key=bitcount, reverse=True):
        if all(a & s != a for s in maximal) and viable(eligible(a)):
            maximal.append(a)

    def common(side, neighbours):
        result = universe
        while side:
            bit = side & -side
            result &= neighbours[bit.bit_length()-1]
            side -= bit
        return result

    for a in maximal:
        neighbours = [eligible(full & ~a & ~h) for h in hits]
        sides = {universe}
        for n in set(neighbours):
            if viable(n):
                sides.update([b & n for b in sides if viable(b & n)])
        for b in sides:
            require(not viable(common(b, neighbours)), "unresolved cover")
    return len(words), len(maximal)


def unequal_control():
    """Check the only degree-six identity in the asymmetric word witness."""
    for t in range(7):
        lhs = 4*t*t*(t-1)**2-(1+t*t)*(t*t+(t*t-3*t+1)**2)
        rhs = -(t*t-4*t+1)*(t**4-2*t**3-2*t+1)
        require(lhs == rhs, "factorization")
    print("PASS polynomial identity for the asymmetric witness")


def replay():
    unequal_control()
    real_boundary()
    totals = []
    for group, n in representatives().items():
        stats = split_check(group)
        counts = [three_inputs(group, pattern) for pattern in strata(group)]
        require(len({w for w, _ in counts}) == 1, "varying survivor count")
        row = (n, counts[0][0], len(counts), sum(v for _, v in counts))
        totals.append(row)
        print("PASS", group, dict(stats), "subsets, words, strata, targets", row)
    require(sorted(totals) == [(9, 49, 2, 352), (18, 53, 2, 556), (18, 57, 2, 456),
                               (18, 62, 14, 1642), (36, 49, 2, 376)], "orbit totals")
    print("PASS", sum(n for n, *_ in totals), "subsets, zero completions")
    same = ((0, 0), (1, 0), (2, 0), (0, 1), (0, 2))
    require(len({tuple(sorted((pi[k], pj[t]) for k, t in same))
                 for pi in ORDERS for pj in ORDERS}) == 9, "last orbit")
    special = [three_inputs(same, e) for e in [()] + [((0, t),) for t in D]]
    require(special == [(68, 146), (68, 138), (68, 174), (68, 174)], "last signed branch")
    print("PASS common omission, signed subfamily", special)
    gaussian_controls(same)
    for mixed in (0, 1, -1):
        cases = [()] + [((0, t),) for t in ([0] if mixed else D)]
        counts = [three_inputs(same, e, mixed) for e in cases]
        expected = [156, 148] if mixed else [156, 148, 157, 157]
        require(counts == [(68, n) for n in expected], "chart counts")
        print("PASS nonreal chart", mixed, counts)


if __name__ == "__main__":
    replay()
