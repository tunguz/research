"""Restore extra answers at non-hub inputs when Alice's two hubs are together."""

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from simple import red, bits, groups, keys, unpack, wt, reduce
from itertools import groupby


def positive(col, z):
    return tuple(col[j] for j in bits(z))


def projection(v, E0, F0, a, b, x, E, y, F, expand=False):
    """List tests needing this extra answer. A nonempty old mask identifies an input."""
    H = red(a)
    ttt = v | 3 * (1 << H.bit_length())
    extra = v & red(b + E + F)
    added = []
    for i, (X, z, R) in enumerate([(x, E, E0), (y, F, F0)]):
        T, *Q = R
        needed = [m for m in Q if m not in z] + [m & ~T for m in b if m & T & ~X]
        t = 1 << (13 + i)
        if any(not m & ~ttt for m in needed):
            added.append((t, 0))
        else:
            for m in needed:
                q = m & ~ttt
                # A previously retained residual containing one slot of
                # this group certifies all its slots are in this group.
                full = red(h for h in b + E + F if h & q)
                for slot in a:
                    if (
                        expand
                        and slot & q
                        and not any(k & slot for k in a if k != slot)
                    ):
                        q |= slot & full
                added.append((t, q))
    return extra, tuple(sorted(added))


def mini(T, w, a, b, x, E, y, F, j):
    """Discard redundant hits and tests while preserving coverage of every word."""
    g = groups(w, a)
    W = [red(t) for t in product(*(q for k, q in enumerate(g) if k != j and k))]
    extra = {}
    for (v, added), multi in T.items():
        what = [
            [h & ~(z | u) for h in b if not h & ~(z | u | v)]
            for z in W
            for u in g[0]
            if not any(not q & ~(z | u) for q in b)
        ]
        keys.need(all(what), "ordinary word for added slot")
        for k, (P, Q) in enumerate([(x, E), (y, F)]):
            m = 8192 << k
            proj = [h & ~P for h in b] + Q
            for u in W:
                if any(not h & ~u for h in proj):
                    continue
                opts = [z & ~u for z in proj if not z & ~(u | v)]
                opts.extend(
                    -1 << i for i, (q, z) in enumerate(added) if q == m and not z & ~u
                )
                keys.need(opts, "incomplete projection")
                what.append(opts)
        keep = v | sum(1 << (27 + i) for i in range(len(added)))
        for z in list(bits(v)) + list(bits(keep & ~v)):
            h = keep ^ z
            if all(
                any((t >= 0 and not t & ~h) or (t < 0 and (-t << 27) & h) for t in opts)
                for opts in what
            ):
                keep = h
        key = keep & v, tuple(p for i, p in enumerate(added) if keep & (1 << (27 + i)))
        extra[key] = False
    return {
        key: v
        for key, v in extra.items()
        if not any(
            not z & ~key[0] and set(y0) <= set(key[1]) and (z, y0) != key
            for z, y0 in extra
        )
    }


def game(j, T, g):
    w, a, b, x, E, y, F = g
    w += "00" + str(j) * len(T)
    hits = a + [x, y] + [m for m, t in T]
    col = {k: sum(1 << i for i, t in enumerate(hits) if k & t) for k in bits(red(a))}
    groups0 = [positive(col, h) for h in b]
    for h, Q in [(8192, E), (16384, F)]:
        groups0.extend((h,) + positive(col, m) for m in Q)
    for h, z in set(a for m, t in T for a in t):
        V = sum(1 << (15 + i) for i, (m, t) in enumerate(T) if (h, z) in t)
        groups0.append((h, V) + positive(col, z))
    return compact(w, reduce(groups0))


def compact(w, g):
    """Combine binary tests with a common side and merge dominated rows."""
    for x in (v for h in g if len(h) == 2 for v in h):
        q = [h for h in g if len(h) == 2 and x in h]
        if len(q) > 1:
            y = red(v for h in q for v in h if v != x)
            return compact(w, reduce([h for h in g if h not in q] + [(x, y)]))
    masks = [
        sum(1 << k for k, t in enumerate(sum(g, ())) if t >> j & 1)
        for j in range(len(w))
    ]
    order = [
        j
        for j, t in enumerate(masks)
        if not any(
            w[j] == w[i] and not v & ~t and (v != t or i < j)
            for i, v in enumerate(masks)
        )
    ]
    if len(w) == len(order):
        return w, g
    q = reduce(
        tuple(sum(1 << i for i, j in enumerate(order) if v >> j & 1) for v in h)
        for h in g
    )
    return compact("".join(w[j] for j in order), q)


def key(t):
    w, q = t
    if len(w) <= 20:
        return keys.canonical(w, q)
    order = [i for x in sorted(set(w)) for i, y in enumerate(w) if y == x]
    return tuple(w.count(x) for x in sorted(set(w))), tuple(
        sorted(
            tuple(
                sorted(
                    sum(1 << i for i, j in enumerate(order) if c >> j & 1) for c in g
                )
            )
            for g in q
        )
    )


def candidates(L, stream, expand=False):
    for i, U in groupby(stream, lambda t: int(t.split()[0])):
        w, a, b, x, E, y, F = unpack(L[i].split(";")[0])
        g = groups(w, a)
        table = set()
        H = red(a)
        forced = {
            k: [
                8192 << i
                for i, (P, Q) in enumerate([(x, E), (y, F)])
                if all(any(not h & ~z for h in [m & ~P for m in b] + Q) for z in g[k])
            ]
            for k in range(1, 5)
        }
        for t in U:
            s, p, q = t.split(":")
            _, j, v = map(int, s.split())
            A = list(map(int, p.split()))
            B = list(map(int, q.split()))
            m, ad = projection(v, A, B, a, b, x, E, y, F, expand)
            if not v and forced[j]:
                ad = tuple(
                    sorted(
                        [(h, z) for h, z in ad if h not in forced[j]]
                        + [(h, 0) for h in forced[j]]
                    )
                )
            labels = tuple(
                (k, z & H) for k, Z in enumerate((A[1:], B[1:])) for z in Z if z & H
            )
            table.add((j, v, ad, labels))
        yield i, forced, table, (w, a, b, x, E, y, F)


def split(table):
    """An old column fixes the old part of its full residual, for each hub."""
    seen = {}
    for j, v, ad, labels in sorted(table):
        for t, h in labels:
            for p in bits(h):
                if (t, p) in seen and seen[t, p] != h:
                    yield from split({e for e in table if (t, h) not in e[-1]})
                    yield from split(
                        {
                            e
                            for e in table
                            if all(r != t or not (p & z) or z == h for r, z in e[-1])
                        }
                    )
                    return
                seen[t, p] = h
    yield table


def duals(L, stream):
    for i, forced, T, g in candidates(L, stream):
        J = sorted({e[0] for e in T})
        if len(J) != 2 or any(t and k not in J for k, t in forced.items()):
            continue
        w, a, b, x, E, y, F = g
        A = groups(w, a)
        W = {red(t) for t in product(*(q for k, q in enumerate(A) if k and k not in J))}
        keys.need(all(any(not h & ~(t | A[0][0]) for h in b) for t in W), "ordinary")
        for U in split(T):
            table = defaultdict(set)
            for j, v, ad, l in U:
                table[j].add((v, ad))
            if len(table) < 2:
                continue
            P = []
            for (v, ad), (u, ec) in product(*(table[j] for j in J)):

                M = []
                for k, (X, Q) in enumerate([(x, E), (y, F)]):
                    h = 8192 << k
                    S = [m & ~X for m in b] + Q + [z for t, z in ad + ec if t == h]
                    M.extend(
                        (h, t) for t in W if not any(not m & ~(t | v | u) for m in S)
                    )
                P.append((v, ad, u, ec, M))
            if P:
                yield i, J, P, g


def simultaneous(g, V, U, M):
    """Can the two projected covers coexist and explain the still-missing words?"""
    w, a, b, x, E, y, F = g
    p, v, ad, A, B = V
    q, u, ed, C, D = U
    if v & u:
        return False
    H = red(a)
    L = H + 1
    V = v | (L if wt(v) < 2 else 0)
    for same in range(1 + int(wt(v) == wt(u) == 1)):
        U = u | ((L if same else 4 * L) if wt(u) < 2 else 0)

        def conv(z):
            return z if same else z & H | ((z & ~H) << 2)

        X = A[0] | C[0]
        Y = B[0] | D[0]
        e = set(A[1:]) | set(map(conv, C[1:]))
        f = set(B[1:]) | set(map(conv, D[1:]))
        if wt(red(e)) != sum(map(wt, e)) or wt(red(f)) != sum(map(wt, f)):
            continue
        h = 0
        clash = False
        for k in e:
            if sum(bool(k & l) for l in f) > 1:
                clash = True
            for l in f:
                if k & l:
                    X |= l & ~k
                    Y |= k & ~l
                    h += max(3 - wt(k | l), 0)
        if clash or h > 1 or any(sum(bool(k & l) for k in e) > 1 for l in f):
            continue
        rows = a + [V, U]
        if (
            X & Y
            or any(wt(t & m) > 1 for t in rows for m in (X, Y))
            or any(sum(bool(t & m) for t in rows) > 1 for m in bits(X | Y))
        ):
            continue

        def extend(t, hub):
            z, Q, r, R = (X, e, Y, f) if hub == 8192 else (Y, f, X, e)
            W = t | V | U
            if any(not m & ~W for m in Q):
                return True

            # Optional marks can only be on singletons and must preserve incidence bounds.
            def ok(mark):
                return (
                    not mark & r
                    and all(wt(t0 & (z | mark)) <= 1 for t0 in rows)
                    and all(sum(bool(t0 & m) for t0 in rows) <= 1 for m in bits(mark))
                )

            if any(m & W & ~z and ok(m & ~(W | z)) for m in b):
                return True
            for a0 in R:
                if a0 & red(Q):
                    continue
                if (a0 & W or W & ~red(set(b) | Q | R)) and ok(a0 & ~(z | W)):
                    return True
            return bool(W & ~red(set(b) | Q | R)) and len(b) + max(len(Q), len(R)) < 8

        if all(extend(t, hub) for hub, t in M):
            return True
    return False


def one(L, stream, workers):
    seeds = set()
    n = 0
    for i, forced, T, g in candidates(L, stream, True):
        w, a, b, x, E, y, F = g
        for j in sorted({t[0] for t in T}):
            if any(t and k != j for k, t in forced.items()):
                continue
            U = {t for t in T if t[0] == j}

            def forgame(S):
                Z = {(v & red(b + E + F), ad): False for _, v, ad, l in S}
                return game(j, mini(Z, *g, j), g)

            z = forgame(U)
            if max(z[0].count(c) for c in z[0]) > 4:
                for V in split(U):
                    seeds.add(forgame(V))
                    n += 1
            else:
                seeds.add(z)

    with ProcessPoolExecutor(workers) as pool:
        result = set(pool.map(key, seeds, chunksize=32))
    keys.need(
        (len(seeds), n, len(result)) == (2287, 576, 413), "one regular enlargement"
    )
    return result


def prune(label, gs):
    """Weaken the claimed zeros of each answer, checking all its words."""
    gh = reduce(gs)
    mask = [
        sum(1 << i for i, v in enumerate(sum(gh, ())) if v >> j & 1)
        for j in range(len(label))
    ]
    extent = []
    z = 0
    for h in gh:
        extent.append(((1 << len(h)) - 1) << z)
        z += len(h)
    for k in range(len(mask)):
        others = groups(label, mask)
        unknown = []
        for t in product(*(q for j, q in enumerate(others) if j != int(label[k]))):
            seen = red(t)
            if any(not h & ~seen for h in extent):
                continue
            opts = [h & ~seen for h in extent if not h & ~(mask[k] | seen)]
            keys.need(opts, "uncovered word at projection")
            unknown.append(opts)
        for b in bits(mask[k]):
            if all(any(not z & b for z in opts) for opts in unknown):
                mask[k] ^= b
                unknown = [[z for z in opts if not z & b] for opts in unknown]
    return compact(
        label,
        reduce(
            tuple(sum(1 << i for i, m in enumerate(mask) if m & t) for t in bits(h))
            for h in extent
        ),
    )


def games(J, P, g):
    w, a, b, x, E, y, F = g
    B = defaultdict(dict)
    for v, ad, u, ec, M in P:
        B[(v, ad)][(u, ec)] = M
    # Common-neighbour intersections give the maximal rectangles of allowed pairs.
    front = set()
    for t0 in B.values():
        t = frozenset(t0)
        front.update([t] + [z & t for z in front if z & t])
    for s in front:
        V = sorted(v for v in B if s <= B[v].keys())
        U = sorted(s)
        T = V + U
        label = w + "00" + str(J[0]) * len(V) + str(J[1]) * len(U)
        hits = a + [x, y] + [m for m, t in T]
        col = {
            k: sum(1 << i for i, u in enumerate(hits) if u & k) for k in bits(red(a))
        }
        gs = [positive(col, h) for h in b]
        for h, Q in [(8192, E), (16384, F)]:
            gs.extend((h,) + positive(col, m) for m in Q)
        for h, z in set(r for m, t in T for r in t):
            W = sum(1 << (15 + i) for i, (m, t) in enumerate(T) if (h, z) in t)
            gs.append((h, W) + positive(col, z))
        for l, v in enumerate(V):
            for k, u in enumerate(U):
                for h, t in B[v][u]:
                    keys.need(v[0] and u[0], "Pair missing a marker")
                    gs.append(
                        (h, 1 << (15 + l), 1 << (15 + len(V) + k)) + positive(col, t)
                    )
        yield compact(label, reduce(gs))


def weaken(z):
    sizes, g = z
    w = "".join(str(i) * k for i, k in enumerate(sizes))
    return keys.canonical(*prune(w, g))


def two(L, stream, workers):
    data = defaultdict(lambda: defaultdict(set))
    for t in stream:
        s, p, q = t.split(":")
        i, j, v = map(int, s.split())
        g = unpack(L[i].split(";")[0])
        A = tuple(map(int, p.split()))
        B = tuple(map(int, q.split()))
        m, ad = projection(v, A, B, *g[1:])
        data[i][j, v, ad].add((j, v, ad, A, B))
    seeds = set()
    cnt = 0
    joined = 0
    for n, (i, J, P, g) in enumerate(duals(L, stream)):
        Q = []
        for v, a, u, e, M in P:
            if M:
                if v & u:
                    continue
                VA = data[i][J[0], v, a]
                UB = data[i][J[1], u, e]
                keys.need(v and u and VA and UB, "unanchored pair")
                if not any(simultaneous(g, A, B, M) for A in VA for B in UB):
                    continue
            if M:
                joined += 1
            Q.append((v, a, u, e, M))
        for z in games(J, Q, g):
            cnt += 1
            seeds.add(z)

    with ProcessPoolExecutor(workers) as pool:
        raw = set(pool.map(key, seeds, chunksize=24))
        result = set(pool.map(weaken, raw, chunksize=4))
    keys.need(
        (cnt, len(seeds), len(raw), len(result)) == (6356, 1082, 415, 37),
        "two regular enlargements",
    )
    print(
        "PASS two ordinary enlargements, additional pairs, games before and after reductions",
        joined,
        cnt,
        len(seeds),
        len(result),
        flush=True,
    )
    return result
