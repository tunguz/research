from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "alice"))
from simple import *
from hub import feasible

P, Q = 8192, 16384


def complete(data, v, req, xy):
    w, a, b, x, E, y, F = data
    B = red(b)
    E = E.copy()
    F = F.copy()
    for k, h in req:
        if not h & B:
            (E if k == 1 else F).append(h)
        else:
            for g in b:
                if g & h:
                    if k == 1:
                        x |= g & ~h
                    else:
                        y |= g & ~h
    shared = {u & t for u in E for t in F if u & t}
    single = {h for h in E + F if not any(h & s for s in shared)}
    opt = {h & ~(x | y) for h in b} | single
    if not all(opt):
        return
    rows = a + [v]
    hits = red(rows)
    free = hits & ~(B | red(E + F))
    solo = sum(h for h in bits(hits) if sum(bool(h & z) for z in rows) == 1)
    unseen = {z | v for z in xy if not any(not h & ~(z | v) for h in opt | shared)}
    used = {h for h in opt | shared if any(not h & ~(z | v) for z in xy)}

    def rec(W, left, fresh, added):
        if not W:
            yield tuple(sorted({t & ~v for t in added | used}))
            return
        z = min(W, key=lambda r: (wt(r & (fresh | red(left))), r))
        for h in left:
            if h & ~(solo | z):
                continue
            t = z & h
            while t:
                if not h & ~(t | solo):
                    yield from rec(
                        {u for u in W if t & ~u}, left - {h}, fresh, added | {t}
                    )
                t = (t - 1) & z & h
        t = z & fresh
        while t:
            yield from rec({u for u in W if t & ~u}, left, fresh & ~t, added | {t})
            t = (t - 1) & z & fresh

    yield from rec(unseen, opt, free, set())


def options(line, stats):
    g, j, *ext = line.split(";")
    j = int(j)
    data = unpack(g)
    w, a, b, x, E, y, F = data
    old = red(a)
    fixed = red(b + E + F)
    core = groups(w, a)
    # Every selected word lacking the two special directions was
    # blocked by the actual B cover. Check the remaining ordinary words.
    unblocked = {
        red(r)
        for r in product(*(core[:j] + core[j + 1 :]))
        if not any(not h & ~red(r) for h in b)
    }
    types = []
    for t in ext:
        v, *z = map(int, t.split())
        req = list(zip(z[::2], z[1::2]))
        if any(not any(not h & ~(r | v) for h in b) for r in unblocked):
            if not feasible(data, j, v & old):
                continue
            raise ValueError("ordinary")
        types.append((v, req))
    if not types:
        return
    for label, gr in project(g):
        # Map old columns into test slots. Distinct columns with identical
        # masks may have merged in project, so reconstruct unreduced groups.
        binary = (P, Q) in gr
        stats["projections"] += 1
        if not binary:
            xy = {red(r) for r in product(*(core[2:j] + core[j + 1 :]))}
            xy = {
                z
                for z in xy
                if not any(not h & ~(x | y | z) for h in b)
                and not any(not h & ~z for h in E + F)
            }
        else:
            xy = set()
        extras = set()
        for v, req in types:
            flags = 0
            tests = set()
            for k, h in req:
                if not h & ~v:
                    flags |= k
                else:
                    tests.add((k, h & ~v))
            tests = tuple(sorted((k, h) for k, h in tests if not flags & k))
            rem = {
                z
                for z in xy
                if not flags
                and not any(not h & ~(z | v | x | y) for h in b)
                and not any(not h & ~(z | v) for h in E + F)
                and not any(not h & ~z for k, h in tests)
            }
            if rem:
                stats["residual"] += 1
                for extra in complete(data, v, req, rem):
                    if 0 not in extra:
                        extras.add(
                            (v & fixed, flags, tests, tuple((z,) for z in extra), ())
                        )
                    elif v & old:
                        extras.add((v & fixed, flags, tests, ((0,),), (v & old, 0)))
                    else:
                        keys.need(any(h & v and h & ~v for k, h in req), "multiplicity")
                        for u in range(2):
                            extras.add((v & fixed, flags, tests, ((0,),), (0, u)))
                continue
            extras.add((v & fixed, flags, tests, (), ()))
        if not extras:
            continue
        cols = {
            m: sum(1 << i for i, h in enumerate(a + [x, y]) if m & h) for m in bits(old)
        }
        T = {}
        private = []
        family = {}
        label = w + "01"
        for v, flags, tests, ids, identity in sorted(extras):
            mark = 1 << len(label)
            label += str(j)
            for m in bits(v):
                cols[m] |= mark
            for k, h in list(tests) + [(k, 0) for k in (1, 2) if flags & k]:
                T[k, h] = T.get((k, h), 0) | mark
            for pair in ids:
                if len(pair) == 1 and pair[0]:
                    T[3, pair[0]] = T.get((3, pair[0]), 0) | mark
                    continue
                if pair == (0,):
                    pair = ()
                if identity[0]:
                    family.setdefault(pair, []).append((mark, identity[0]))
                else:
                    private.append((P, Q, mark) + pair)
        for pair, terms in family.items():
            while terms:
                u = max(
                    bits(red(t for m, t in terms)),
                    key=lambda i: sum(bool(i & t) for m, t in terms),
                )
                private.append((P, Q, sum(m for m, t in terms if u & t)) + pair)
                terms = [(m, t) for m, t in terms if not t & u]
        base = [tuple(cols[m] for m in bits(h)) for h in b]
        for k, S in [(P, E), (Q, F)]:
            base.extend((k,) + tuple(cols[m] for m in bits(h)) for h in S)
        base.extend(
            ((P, Q, slots) if k == 3 else ((P if k == 1 else Q), slots))
            + tuple(cols[m] & 32767 for m in bits(t))
            for (k, t), slots in T.items()
        )
        base.extend(h for h in gr if P in h and Q in h)
        base.extend(private)
        small = shrink(label, base)
        yield small


def shrink(w, g):
    while True:
        g = list(reduce(g))
        g = [
            h
            for h in g
            if not any(f != h and all(any(not x & ~z for x in h) for z in f) for f in g)
        ]
        # Remove any Alice choice that has all prohibitions of another.
        p = [
            sum(1 << j for j, z in enumerate(sum(g, ())) if z >> i & 1)
            for i in range(len(w))
        ]
        kept = [
            i
            for i, h in enumerate(p)
            if not any(
                w[i] == w[k] and not z & ~h and (z != h or k < i)
                for k, z in enumerate(p)
            )
        ]
        if len(kept) == len(w):
            return w, tuple(g)
        w = "".join(w[i] for i in kept)
        g = [
            tuple(sum(1 << i for i, k in enumerate(kept) if z >> k & 1) for z in h)
            for h in g
        ]


def compress(w, g):
    k = max(set(w), key=lambda v: (w.count(v), v))
    R = [i for i, x in enumerate(w) if x == k]
    if len(R) <= 3:
        return w, g
    sub = []
    for z in product(
        *[l for i, l in enumerate(groups(w, range(len(w)))) if i != int(k)]
    ):
        m = sum(1 << i for i in z)
        opts = [tuple(c for c in h if not c & m) for h in g]
        if not any(not h for h in opts):
            sub.append(opts)
    masks = [sum(1 << i for i in R if c >> i & 1) for c in sum(g, ())]
    res = []
    left = sum(1 << i for i in R)
    while left:

        def ok(z):
            return all(any(all(not z & ~c for c in h) for h in opts) for opts in sub)

        trial = set([1 << i for i in keys.slots(left)])
        while True:
            nxt = {
                t | (1 << i)
                for t in trial
                for i in keys.slots(left & ~t)
                if (1 << i) > t and ok(t | (1 << i))
            }
            if not nxt or len(nxt) > 5000:
                break
            trial = nxt
        z = max(trial, key=lambda z: (wt(z), sum(not z & ~c for c in masks), -z))
        res.append(z)
        left &= ~z
    masks = [1 << i for i, x in enumerate(w) if x != k] + res
    lab = w.replace(k, "") + k * len(res)
    return shrink(
        lab,
        [
            tuple(sum(1 << i for i, z in enumerate(masks) if not z & ~c) for c in h)
            for h in g
        ],
    )


def canon(p):
    w, g = p
    for row in product(*groups(w, range(len(w)))):
        m = sum(1 << i for i in row)
        if not any(all(c & m for c in h) for h in g):
            raise ValueError(("uncovered", w, g, row))
    return keys.canonical(w, g)


def binary(w, g):
    # Two binary tests (U,V) and (U,W) give a test (U,V union W).
    while True:
        for z in (c for h in g if len(h) == 2 for c in h):
            pairs = [h for h in g if len(h) == 2 and z in h]
            if len(pairs) > 1:
                t = red(c for h in pairs for c in h if c != z)
                w, g = shrink(w, [h for h in g if h not in pairs] + [(z, t)])
                break
        else:
            return w, g


def batch(lines):
    counts = Counter()
    games = set()
    for line in lines:
        stats = Counter()
        raw = list(options(line, stats))
        counts.update(stats)
        if stats["residual"] or any(len(w) > 19 or len(g) > 16 for w, g in raw):
            counts["pooled"] += 1
            raw = [compress(*binary(w, g)) for w, g in raw]
        games.update(raw)
    return counts, games


def generate(lines, n):
    totals = Counter()
    games = set()
    with ProcessPoolExecutor(n) as pool:
        for counts, part in pool.map(
            batch, [lines[i : i + 100] for i in range(0, len(lines), 100)]
        ):
            totals.update(counts)
            games.update(part)
        print("Ordinary input projections", dict(totals), len(games), flush=True)
        result = set(pool.map(canon, sorted(games), chunksize=35))
    print("Ordinary input keys", len(result), flush=True)
    return result
