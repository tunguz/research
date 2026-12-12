"""Complete the partial covers and test all enlarged Alice measurements."""

from itertools import combinations, product
from collections import Counter
from one import canonical, need


def parse(s):
    w, *t = s.split()
    g = []
    h = []
    for m in map(int, t):
        if m:
            h.append(m)
        else:
            g.append(tuple(sorted(h)))
            h = []
    return w, tuple(sorted(g))


def unpack(k):
    sizes, g = k
    r = sizes.count(2)
    A = []
    p = 1
    for j in sizes[1:]:
        A.append([1 << u for u in range(p, p + j)])
        p += j
    return r, A, g


def copied(line):
    w, g = parse(line[1:])
    if line[0] == "0":
        return 0, canonical(w, g)
    # A singleton marks the extra input containing x during relabelling.
    mark = sum(1 << i for i, t in enumerate(w) if t == str(int(line[0]) + 1))
    s, h = canonical(w, g + ((mark,),))
    (m,) = [q[0] for q in h if len(q) == 1]
    c = 2 + ((m & -m).bit_length() - 1 - 5) // 3
    return c, (s, tuple(q for q in h if len(q) != 1))


def complete(k):
    r, A, g = unpack(k)
    flat = sum(g, ())
    av = {p: 2 - sum(bool(p & m) for m in flat) for O in A for p in O}
    used = set(m ^ 1 for m in flat if m & 1 and m > 1)
    eligible = [p for p, m in av.items() if m and p not in used]
    # Add optional x marks and recover the columns hidden in pure x blocks.
    forms = []

    for h in g:
        opts = []
        if 1 in h:
            h0 = tuple(i for i in h if i != 1)
            for c in range(len(eligible) + 1):
                for S in combinations(eligible, c):
                    y = h0 + tuple(i | 1 for i in S)
                    opts.append((tuple(sorted(y + (1,) * max(3 - len(y), 0))), set(S)))
                    if len(y) >= 3:
                        opts.append((tuple(sorted(y + (1,))), set(S)))
        else:
            extra = [i for i in sorted(set(h)) if not i & (i - 1) and i not in used]
            for c in range(min(len(h) - 1 - sum(z & 1 for z in h), len(extra)) + 1):
                for S in combinations(extra, c):
                    y = list(h)
                    for i in S:
                        y[y.index(i)] |= 1
                    opts.append((tuple(sorted(y)), set(S)))
        forms.append(opts)

    def rec(pos, known, g0, sing, both):
        if pos == len(forms):
            yield (k[0], tuple(sorted(g0)))
            return
        for h, S in forms[pos]:
            if known & S:
                continue
            non = [z for z in h if not z & 1]
            if not non:
                continue
            q = non[0] if len(non) == 1 else 0
            t = (non[0] & non[1]) if len(non) == 2 else 0
            if sing and q or (sing | q) and (both | t):
                continue
            yield from rec(pos + 1, known | S, g0 + [h], sing | q, both | t)

    yield from rec(0, used, [], 0, 0)


def prepare(k, copy=0):
    r, A, g = unpack(k)
    pair = [p for O in A for p in O if any(all(c & (1 | p) for c in h) for h in g)]
    if any(set(A[h]) <= set(pair) for h in range(r, 5) if h != copy):
        return None
    avail = {p: 2 - sum(bool(p & m) for h in g for m in h) for O in A for p in O}
    flat = sum(g, ())
    masks = []
    t = 0
    for h in g:
        masks.append(((1 << len(h)) - 1) << t)
        t += len(h)
    single = [j for j, z in enumerate(flat) if not z & (z - 1)]
    hits = {
        p: sum(1 << i for i, v in enumerate(flat) if v & p) for p in list(avail) + [1]
    }
    one = any(sum(z % 2 == 0 for z in h) == 1 for h in g)
    # A unique residual slot is Gx. Every G-orthogonal extra ray must
    # hit that particular slot, even when another group also blocks the pair.
    unique = next((m & ~hits[1] for m in masks if bin(m & ~hits[1]).count("1") == 1), 0)
    # Prioritize non-G-orthogonal choices in each group.
    found = {}
    for j in range(r, 5):
        words = (
            [
                1 + sum(W)
                for W in product(*(A[h] for h in range(r, 5) if h != j and h != copy))
            ]
            if j != copy
            else []
        )
        words += [sum(W) for W in product(*(A[:j] + A[j + 1 :]))]
        lower = []
        for W in words:
            hit = sum(1 << i for i, v in enumerate(flat) if v & W)
            if any(not h & ~hit for h in masks):
                continue
            free = [p for p, v in avail.items() if p & W for _ in range(v)]
            lower.append((1 if W & 1 else 0, hit, tuple(free), W))
        lower.sort()
        for t in range(3):
            for sel in combinations(single, t):
                if t == 2 and flat[sel[0]] & flat[sel[1]]:
                    continue
                add = sum(1 << i for i in sel)
                un = [
                    (isx, hit, free, W)
                    for isx, hit, free, W in lower
                    if not any(not m & ~(hit | add) for m in masks)
                ]
                if any(
                    len(free) + 2 - t < (1 + one if isx else 3)
                    for isx, hit, free, W in un
                ):
                    continue
                # One spare incidence forces both of y’s into the same triple.
                forced = {free[0] for x, hit, free, W in un if not x and len(free) == 1}
                if (
                    any(hits[p] & hits[q] for p, q in combinations(forced, 2))
                    or len(forced) > 2
                ):
                    continue
                needpair = any(x and not free for x, hit, free, W in un)
                if needpair and (
                    len(forced) > 1 or any(hits[p] & hits[1] for p in forced)
                ):
                    continue
                if needpair and one:
                    continue
                if one and set(A[j]) & set(pair) and not (add & unique):
                    continue
                active = 0
                if any(not x for x, hit, free, W in un):
                    active = 2
                elif un:
                    if needpair or set(A[j]) & set(pair):
                        active = 1
                    else:
                        active = 3
                found.setdefault(j, set()).add((active, add))
    return found


def game(k, c, allowed):
    r, A, g = unpack(k)
    if allowed:
        need(len(allowed) == 1, "many extensions")
        ((j, t),) = allowed.items()
    else:
        j = None
        t = set()
    usebinary = any(i == 1 for i, z in t)
    need(all(i in (0, 1) for i, z in t), "new groups")
    if usebinary:
        g = g + ((1, 0),)
    flat = sum(g, ())
    hz = {p: sum(1 << i for i, m in enumerate(flat) if p & m) for p in [1] + sum(A, [])}
    masks = [
        [hz[p] for p in h] + ([hz[1]] if q < r or q == c else [])
        for q, h in enumerate(A)
    ]
    if t:
        masks[j].extend(add | (kind << (len(flat) - 1)) for kind, add in sorted(t))
    # A less restrictive answer can absorb each dominated answer.
    for i, h in enumerate(masks):
        masks[i] = sorted(
            z for z in set(h) if not any(z != q and z & q == q for q in h)
        )
    rows = sum(masks, [])
    cols = [
        sum(1 << j for j, h in enumerate(rows) if h >> i & 1) for i in range(len(flat))
    ]
    groups = []
    u = 0
    for h in g:
        cand = cols[u : u + len(h)]
        u += len(h)
        groups.append(
            tuple(
                sorted(
                    z for z in set(cand) if not any(z != q and z & q == q for q in cand)
                )
            )
        )
    w = "".join(str(i) * len(h) for i, h in enumerate(masks))
    return canonical(w, tuple(groups))


def certjob(z):
    c, k = z
    base = game(k, c, {})
    rows = set()
    counts = Counter()
    for comp in complete(k):
        a = prepare(comp, c)
        if a is None:
            counts["rejected"] += 1
            continue
        if not a:
            rows.add(base)
            counts["direct"] += 1
        else:
            t = game(comp, c, a)
            rows.add(t)
            counts["lift"] += 1
    return rows, counts
